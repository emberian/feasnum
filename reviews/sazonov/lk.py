"""Cut-free classical sequent proofs for the FEAS derivations.

The calculus is Gentzen's LK without the cut rule: shared-context right and
left rules, atomic initial sequents, and the equality rules as non-logical
right rules. Weakening is an explicit rule. Contraction is not needed; a
sequent is a pair of sets.

The one classical rule that is not an intuitionistic left or right rule is
`raa`, the sequent form of Prawitz's ⊥c:

    Γ, ¬A ⇒ ⊥
    --------- raa
    Γ ⇒ A

It is not cut. Fact 5 and Fact 3 never use it. The threshold proof uses it
exactly where the natural deduction uses ⊥c, and the discharged formula is
removed rather than cut against.

`translate(nd)` turns a normal derivation from proofs.py into a proof in this
calculus. Elimination spines that start at an axiom or a hypothesis become
left rules, so an implication elimination is →L rather than a cut on the
implication. The 1024-step chain in Fact 5 is the same shape: each modus
ponens is →L against the open universal hypothesis.
"""

from __future__ import annotations

from feaslib import (
    by_serial,
    Add,
    All,
    And,
    Bot,
    Eq,
    Ex,
    F,
    Imp,
    Le,
    Log,
    NDError,
    Neg,
    check_nd,
    dag_nodes,
    free_form,
    pp_form,
    subst_form,
)


class LKError(Exception):
    pass


def _sole(formulas, what):
    if len(formulas) != 1:
        raise LKError(f"{what}: expected one formula, found {len(formulas)}")
    return next(iter(formulas))


_LK = {}


def LK(key):
    hit = _LK.get(key)
    if hit is None:
        _LK[key] = key
        return key
    return hit


def _seq(left, right):
    return (frozenset(left), frozenset(right))


_LK_CHECK = {}


def check_lk(node):
    hit = _LK_CHECK.get(node)
    if hit is not None:
        if isinstance(hit, Exception):
            raise hit
        return hit
    try:
        result = _check_lk(node)
    except LKError as e:
        _LK_CHECK[node] = e
        raise
    _LK_CHECK[node] = result
    return result


def _check_lk(node):
    r = node[0]
    if r == "init":
        _, sequent, atom = node
        left, right = sequent
        if atom[0] not in ("bot", "=", "<="):
            raise LKError("init is not atomic")
        if atom not in left or atom not in right:
            raise LKError("init atom missing from a side")
        return sequent
    if r == "refl":
        _, sequent, term = node
        left, right = sequent
        if Eq(term, term) not in right:
            raise LKError("refl")
        return sequent
    if r == "weakL":
        _, child, formula = node
        left, right = check_lk(child)
        return _seq(set(left) | {formula}, right)
    if r == "weakR":
        _, child, formula = node
        left, right = check_lk(child)
        return _seq(left, set(right) | {formula})
    if r == "andR":
        _, p, q = node
        lp, rp = check_lk(p)
        lq, rq = check_lk(q)
        if lp != lq:
            raise LKError("∧R contexts differ")
        a = _sole(rp, "∧R left premise")
        b = _sole(rq, "∧R right premise")
        return _seq(lp, {And(a, b)})
    if r == "andL":
        _, child, conj = node
        left, right = check_lk(child)
        if conj[0] != "and":
            raise LKError("∧L")
        # Premise carries one conjunct; the conjunction replaces it.
        # Which conjunct is the one present and absent from the conclusion.
        present = [c for c in (conj[1], conj[2]) if c in left]
        if len(present) != 1:
            raise LKError("∧L: expected exactly one conjunct on the left")
        conjunct = present[0]
        if conj in left:
            raise LKError("∧L: conjunction already on the left")
        return _seq((set(left) - {conjunct}) | {conj}, right)
    if r == "impR":
        _, child, imp = node
        left, right = check_lk(child)
        if imp[0] != "imp":
            raise LKError("→R")
        antecedent, consequent = imp[1], imp[2]
        if antecedent not in left:
            raise LKError("→R antecedent not assumed")
        if _sole(right, "→R") != consequent:
            raise LKError("→R consequent")
        return _seq(set(left) - {antecedent}, {imp})
    if r == "impL":
        _, p, q, imp = node
        lp, rp = check_lk(p)
        lq, rq = check_lk(q)
        if imp[0] != "imp":
            raise LKError("→L")
        antecedent, consequent = imp[1], imp[2]
        if lq != set(lp) | {consequent}:
            raise LKError("→L consequent context")
        if rp != set(rq) | {antecedent}:
            raise LKError("→L antecedent context")
        return _seq(set(lp) | {imp}, rq)
    if r == "allR":
        _, child, form = node
        left, right = check_lk(child)
        if form[0] != "all":
            raise LKError("∀R")
        var, body = form[1], form[2]
        if _sole(right, "∀R") != body:
            raise LKError("∀R body")
        conclusion = _seq(left, {form})
        _eigen(var, conclusion, "∀R")
        return conclusion
    if r == "allL":
        _, child, form, instance, term = node
        left, right = check_lk(child)
        if form[0] != "all":
            raise LKError("∀L")
        if subst_form(form[2], form[1], term) != instance:
            raise LKError("∀L instance is not the stated substitution")
        if form not in left or instance not in left:
            raise LKError("∀L premise does not contain the quantifier and the instance")
        if instance == form:
            raise LKError("∀L instance coincides with the quantifier")
        return _seq(set(left) - {instance}, right)
    if r == "exR":
        _, child, form, instance, term = node
        left, right = check_lk(child)
        if form[0] != "ex":
            raise LKError("∃R")
        if subst_form(form[2], form[1], term) != instance:
            raise LKError("∃R instance is not the stated substitution")
        if _sole(right, "∃R") != instance:
            raise LKError("∃R instance")
        return _seq(left, {form})
    if r == "exL":
        _, child, form = node
        left, right = check_lk(child)
        if form[0] != "ex":
            raise LKError("∃L")
        var, body = form[1], form[2]
        if body not in left:
            raise LKError("∃L matrix missing")
        if form in left and form != body:
            raise LKError("∃L existential already on the left")
        conclusion = _seq((set(left) - {body}) | {form}, right)
        _eigen(var, conclusion, "∃L")
        return conclusion
    if r == "raa":
        _, child, form = node
        left, right = check_lk(child)
        neg = Neg(form)
        if neg not in left:
            raise LKError("raa does not have ¬A on the left")
        if _sole(right, "raa") != Bot():
            raise LKError("raa premise is not ⊥")
        return _seq(set(left) - {neg}, {form})
    if r == "sym":
        _, child = node
        left, right = check_lk(child)
        eq = _sole(right, "sym")
        if eq[0] != "=":
            raise LKError("sym")
        return _seq(left, {Eq(eq[2], eq[1])})
    if r == "trans":
        return _bin_eq(node, _trans_out)
    if r == "addCong":
        return _bin_eq(node, _add_out)
    if r == "logCong":
        return _un_eq(node, _log_out)
    if r == "fCong":
        return _un_eq(node, _f_out)
    if r == "leL":
        return _bin_eq(node, _lel_out)
    if r == "leR":
        return _bin_eq(node, _ler_out)
    if r == "neqCong":
        return _bin_eq(node, _neq_out)
    raise LKError(f"unknown lk rule {r}")


def _eigen(var, sequent, what):
    left, right = sequent
    for formula in left | right:
        if var in free_form(formula):
            raise LKError(f"{what} eigenvariable {var} free in {pp_form(formula)}")


def _bin_eq(node, build):
    _, p, q = node
    lp, rp = check_lk(p)
    lq, rq = check_lk(q)
    if lp != lq:
        raise LKError(f"{node[0]} contexts differ")
    e1 = _sole(rp, node[0])
    e2 = _sole(rq, node[0])
    out = build(e1, e2)
    return _seq(lp, {out})


def _un_eq(node, build):
    _, child = node
    left, right = check_lk(child)
    return _seq(left, {build(_sole(right, node[0]))})


def _trans_out(e1, e2):
    if e1[0] != "=" or e2[0] != "=" or e1[2] != e2[1]:
        raise LKError("trans")
    return Eq(e1[1], e2[2])


def _add_out(e1, e2):
    if e1[0] != "=" or e2[0] != "=":
        raise LKError("addCong")
    return Eq(Add(e1[1], e2[1]), Add(e1[2], e2[2]))


def _log_out(e1):
    if e1[0] != "=":
        raise LKError("logCong")
    return Eq(Log(e1[1]), Log(e1[2]))


def _f_out(e1):
    if e1[0] != "=":
        raise LKError("fCong")
    return Eq(F(e1[1]), F(e1[2]))


def _lel_out(e1, e2):
    # From t = s and t ≤ u infer s ≤ u.
    if e1[0] != "=" or e2[0] != "<=" or e2[1] != e1[1]:
        raise LKError("leL")
    return Le(e1[2], e2[2])


def _ler_out(e1, e2):
    # From t = s and u ≤ t infer u ≤ s.
    if e1[0] != "=" or e2[0] != "<=" or e2[2] != e1[1]:
        raise LKError("leR")
    return Le(e2[1], e1[2])


def _neq_out(e1, e2):
    # From t = s and (t = r → ⊥) infer (s = r → ⊥).
    if e1[0] != "=" or e2 != Neg(Eq(e1[1], _neq_rhs(e2))):
        raise LKError("neqCong")
    return Neg(Eq(e1[2], _neq_rhs(e2)))


def _neq_rhs(e2):
    if e2[0] != "imp" or e2[2] != Bot() or e2[1][0] != "=":
        raise LKError("neqCong shape")
    return e2[1][2]


# ---- constructors ----------------------------------------------------------

def lk_init(atom):
    return LK(("init", _seq({atom}, {atom}), atom))


def lk_refl(term):
    return LK(("refl", _seq((), {Eq(term, term)}), term))


def lk_weakL(child, formula):
    left, _ = check_lk(child)
    if formula in left:
        return child
    return LK(("weakL", child, formula))


def lk_weakR(child, formula):
    _, right = check_lk(child)
    if formula in right:
        return child
    return LK(("weakR", child, formula))


def lk_weakL_all(child, formulas):
    for formula in by_serial(formulas):
        child = lk_weakL(child, formula)
    return child


def lk_andR(p, q):
    return LK(("andR", p, q))


def lk_andL(child, conj):
    return LK(("andL", child, conj))


def lk_impR(child, imp):
    return LK(("impR", child, imp))


def lk_impL(p, q, imp):
    return LK(("impL", p, q, imp))


def lk_allR(child, form):
    return LK(("allR", child, form))


def lk_allL(child, form, instance, term):
    """term is stored so the checker can recompute the instance."""
    expect = subst_form(form[2], form[1], term)
    if expect != instance:
        raise LKError(
            f"∀L instance mismatch\n  term gives {pp_form(expect)}\n  have {pp_form(instance)}"
        )
    return LK(("allL", child, form, instance, term))


def lk_exR(child, form, instance, term):
    expect = subst_form(form[2], form[1], term)
    if expect != instance:
        raise LKError("∃R instance mismatch")
    return LK(("exR", child, form, instance, term))


def lk_exL(child, form):
    return LK(("exL", child, form))


def lk_raa(child, form):
    return LK(("raa", child, form))


def lk_sym(child):
    return LK(("sym", child))


def lk_trans(p, q):
    return LK(("trans", p, q))


def lk_addCong(p, q):
    return LK(("addCong", p, q))


def lk_logCong(child):
    return LK(("logCong", child))


def lk_fCong(child):
    return LK(("fCong", child))


def lk_leL(eq, le):
    return LK(("leL", eq, le))


def lk_leR(eq, le):
    return LK(("leR", eq, le))


def lk_neqCong(eq, neq):
    return LK(("neqCong", eq, neq))


# ---- identity expansion ----------------------------------------------------

def ident(formula):
    """Cut-free proof of A ⇒ A."""
    k = formula[0]
    if k in ("bot", "=", "<="):
        return lk_init(formula)
    if k == "and":
        a = lk_weakL(ident(formula[1]), formula[2])
        b = lk_weakL(ident(formula[2]), formula[1])
        both = lk_andR(a, b)  # A, B ⇒ A∧B
        return lk_andL_both(both, formula)
    if k == "imp":
        antecedent, consequent = formula[1], formula[2]
        # A ⇒ A, B  and  A, B ⇒ B, then →L, then →R.
        left = lk_weakR(ident(antecedent), consequent)
        right = lk_weakL(ident(consequent), antecedent)
        stepped = lk_impL(left, right, formula)  # A, A→B ⇒ B
        return lk_impR(stepped, formula)
    if k == "all":
        body = ident(formula[2])
        held = lk_weakL(body, formula)  # ∀, A(a) ⇒ A(a)
        peeled = lk_allL(held, formula, formula[2], _eigen_term(formula[1]))
        return lk_allR(peeled, formula)
    if k == "ex":
        body = ident(formula[2])
        introduced = lk_exR(body, formula, formula[2], _eigen_term(formula[1]))
        return lk_exL(introduced, formula)
    raise LKError(f"ident: {k}")


def _eigen_term(var):
    from feaslib import V
    return V(var)


def lk_andL_both(child, conj):
    """From A, B, Γ ⇒ Δ infer A∧B, Γ ⇒ Δ. Two one-sided ∧L steps.

    The intermediate sequent has the conjunction and the remaining conjunct.
    A set sequent cannot hold both if we remove one conjunct at a time while
    the other must stay: first step replaces A by A∧B, leaving B and A∧B;
    second step must replace B by A∧B, which is already there. The one-sided
    rule refuses that. So this is a primitive combined step, still cut-free:
    it is G3c's ∧L.
    """
    return LK(("andLboth", child, conj))


# G3c ∧L was not in the first dispatcher. Extend _check_lk.
_ORIG_CHECK = _check_lk


def _check_lk(node):
    if node[0] == "andLboth":
        _, child, conj = node
        left, right = check_lk(child)
        if conj[0] != "and":
            raise LKError("∧L")
        a, b = conj[1], conj[2]
        if a not in left or b not in left:
            raise LKError("∧L: both conjuncts must be on the left")
        if conj in left and conj not in (a, b):
            raise LKError("∧L: conjunction already present")
        new_left = (set(left) - {a, b}) | {conj}
        return _seq(new_left, right)
    return _ORIG_CHECK(node)


# ---- translation -----------------------------------------------------------

def _seq_of(node):
    return check_lk(node)


def _conc(nd):
    formula, _, _ = check_nd(nd)
    return formula


def dissolve_left(nd, proof):
    """Replace conclusion(nd) on the left of proof by left rules.

    The right side is left untouched. A hypothesis or an axiom leaf stays:
    it is a legitimate antecedent formula, not a cut formula.
    """
    r = nd[0]
    if r in ("hyp", "ax"):
        return proof
    if r == "allE":
        child, term = nd[1], nd[2]
        univ = _conc(child)
        instance = _conc(nd)
        proof = lk_weakL(proof, univ)
        proof = lk_allL(proof, univ, instance, term)
        return dissolve_left(child, proof)
    if r in ("andEl", "andEr"):
        child = nd[1]
        conj = _conc(child)
        proof = lk_andL(proof, conj)
        return dissolve_left(child, proof)
    raise LKError(f"no cut-free left reading of {r}")


def _align_left(proof, formulas):
    return lk_weakL_all(proof, formulas)


def translate_implication(major, minor, consumer=None):
    """→L, then read the major premise as left rules.

    consumer, when given, is a proof with the consequent on the left. It is
    the second premise of →L. Fact 5's last step passes the refutation of
    M(ν(1024)) here, so the chain never cuts on M(ν(k)).
    """
    implication = _conc(major)
    if implication[0] != "imp":
        raise LKError("→L major is not an implication")
    antecedent, consequent = implication[1], implication[2]
    minor_p = translate(minor)
    minor_left, minor_right = _seq_of(minor_p)
    if _sole(minor_right, "→L minor") != antecedent:
        raise LKError("→L minor does not prove the antecedent")
    if consumer is None:
        gamma = minor_left
        delta = frozenset([consequent])
        second = _align_left(ident(consequent), gamma)
    else:
        cons_left, cons_right = _seq_of(consumer)
        if consequent not in cons_left:
            raise LKError("consumer does not have the consequent on the left")
        gamma = set(minor_left) | (set(cons_left) - {consequent})
        delta = cons_right
        if antecedent in delta:
            raise LKError("→L antecedent already in the target succedent")
        minor_p = _align_left(minor_p, gamma - set(minor_left))
        second = _align_left(consumer, gamma - set(cons_left))
    first = second_right = None
    # First premise: Γ ⇒ Δ, A. Minor currently proves Γ0 ⇒ A.
    extra_right = set(delta) - set(_seq_of(minor_p)[1])
    first = minor_p
    for formula in by_serial(extra_right):
        first = lk_weakR(first, formula)
    stepped = lk_impL(first, second, implication)
    return dissolve_left(major, stepped)


_TRANSLATED = {}


def translate(nd):
    hit = _TRANSLATED.get(nd)
    if hit is not None:
        return hit
    result = _translate(nd)
    _TRANSLATED[nd] = result
    return result


def _translate(nd):
    r = nd[0]
    if r == "hyp" or r == "ax":
        return ident(nd[2])
    if r == "refl":
        return lk_refl(nd[1])
    if r == "andI":
        p = translate(nd[1])
        q = translate(nd[2])
        lp, _ = _seq_of(p)
        lq, _ = _seq_of(q)
        p = _align_left(p, set(lq) - set(lp))
        q = _align_left(q, set(lp) - set(lq))
        return lk_andR(p, q)
    if r == "impI":
        _, _label, antecedent, child = nd
        body = _align_left(translate(child), [antecedent])
        return lk_impR(body, Imp(antecedent, _conc(child)))
    if r == "allI":
        _, var, child = nd
        return lk_allR(translate(child), All(var, _conc(child)))
    if r == "exI":
        _, var, witness, child, conclusion = nd
        return lk_exR(translate(child), conclusion, _conc(child), witness)
    if r == "botC":
        _, _label, conclusion, child = nd
        return lk_raa(translate(child), conclusion)
    if r == "sym":
        return lk_sym(translate(nd[1]))
    if r == "trans":
        return _eq2(nd, lk_trans)
    if r == "addCong":
        return _eq2(nd, lk_addCong)
    if r == "logCong":
        return lk_logCong(translate(nd[1]))
    if r == "fCong":
        return lk_fCong(translate(nd[1]))
    if r == "leL":
        return _eq2(nd, lk_leL)
    if r == "leR":
        return _eq2(nd, lk_leR)
    if r == "neqCong":
        return _eq2(nd, lk_neqCong)
    if r == "allE" or r in ("andEl", "andEr"):
        return dissolve_left(nd, ident(_conc(nd)))
    if r == "impE":
        return translate_implication(nd[1], nd[2])
    if r == "exE":
        return _translate_exE(nd)
    if r == "botE":
        raise LKError("botE is unused in these proofs")
    raise LKError(f"no translation of {r}")


def _eq2(nd, builder):
    p = translate(nd[1])
    q = translate(nd[2])
    lp, _ = _seq_of(p)
    lq, _ = _seq_of(q)
    p = _align_left(p, set(lq) - set(lp))
    q = _align_left(q, set(lp) - set(lq))
    return builder(p, q)


def _translate_exE(nd):
    _, major, minor, var, _label = nd
    existential = _conc(major)
    if existential[0] != "ex" or existential[1] != var:
        raise LKError("∃L variable")
    base = lk_exL(translate(minor), existential)
    if major[0] == "hyp":
        return base
    return _consume(major, base)


def _consume(nd, consumer):
    """Use nd as a proof of E on the right, and consumer as a use of E on the left."""
    if nd[0] == "hyp":
        return consumer
    if nd[0] == "impE":
        return translate_implication(nd[1], nd[2], consumer)
    raise LKError(f"cannot consume a {nd[0]} without cut")


def _axioms_and_opens(nd, acc_ax=None, acc_open=None, seen=None):
    if acc_ax is None:
        acc_ax = set()
        acc_open = set()
        seen = set()
    if nd in seen:
        return acc_ax, acc_open
    seen.add(nd)
    r = nd[0]
    if r == "ax":
        acc_ax.add(nd[2])
    elif r == "hyp":
        acc_open.add(nd[2])
    from feaslib import _children
    for child in _children(nd):
        _axioms_and_opens(child, acc_ax, acc_open, seen)
    return acc_ax, acc_open


def lk_dag(node, seen=None):
    if seen is None:
        seen = set()
    if node in seen:
        return seen
    seen.add(node)
    for item in node[1:]:
        if isinstance(item, tuple) and item and isinstance(item[0], str) and item[0] in _LK_RULES:
            lk_dag(item, seen)
    return seen


_LK_RULES = {
    "init", "refl", "weakL", "weakR", "andR", "andL", "andLboth", "impR", "impL",
    "allR", "allL", "exR", "exL", "raa", "sym", "trans", "addCong", "logCong",
    "fCong", "leL", "leR", "neqCong",
}


def assert_translation(nd, expect_formula=None):
    """The translated end-sequent is axioms, open assumptions ⇒ conclusion.

    No cut node exists in the calculus, so this is a cut-free proof of that sequent.
    """
    formula, opens, _names = check_nd(nd)
    if expect_formula is not None and formula != expect_formula:
        raise LKError("natural deduction conclusion mismatch")
    if opens:
        raise LKError("translation target still has open assumptions")
    proof = translate(nd)
    left, right = check_lk(proof)
    if right != frozenset([formula]):
        raise LKError(
            f"succedent {sorted(pp_form(f) for f in right)} != {pp_form(formula)}"
        )
    axioms, _opens_in_tree = _axioms_and_opens(nd)
    # Discharged hypotheses are not end-sequent antecedents. check_nd says
    # which assumptions survived; for a closed proof that set is empty, and
    # every surviving left formula must be an axiom leaf.
    extra = set(left) - axioms
    missing = axioms - set(left)
    if extra or missing:
        raise LKError(
            "antecedent mismatch\n  extra "
            + ", ".join(pp_form(f) for f in list(extra)[:6])
            + "\n  missing "
            + ", ".join(pp_form(f) for f in list(missing)[:6])
        )
    return {
        "lk_lines": len(lk_dag(proof)),
        "raa": _count_rule(proof, "raa"),
        "axioms": len(axioms),
    }


def _count_rule(node, rule, seen=None):
    if seen is None:
        seen = set()
    if node in seen:
        return 0
    seen.add(node)
    total = 1 if node[0] == rule else 0
    for item in node[1:]:
        if isinstance(item, tuple) and item and isinstance(item[0], str) and item[0] in _LK_RULES:
            total += _count_rule(item, rule, seen)
    return total


