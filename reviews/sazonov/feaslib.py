"""Prawitz-normal classical ND and cut-free G3c for Sazonov's FEAS.

Term-size conventions (every constant, variable, and the symbols log, f, +,
'(', ')' count as one symbol where they occur):

  (i)   leaf count λ     — number of leaves (constants and variables)
  (ii)  AST node count α — every node, including function symbols
  (iii) parenthesised infix π
            c, x              ↦ 1
            (t + s)           ↦ π(t) + π(s) + 3
            log(t), f(t)      ↦ π(t) + 3
"""

from __future__ import annotations

import math
from functools import lru_cache

# ---------------------------------------------------------------------------
# Terms and formulas. Interned tuples.
# ---------------------------------------------------------------------------

_term_pool: dict = {}
_form_pool: dict = {}


_serial: dict = {}


def _I(pool, key):
    hit = pool.get(key)
    if hit is None:
        pool[key] = key
        _serial[key] = len(_serial)
        return key
    return hit


def serial(x):
    """Creation index of an interned term or formula.

    A total order that does not depend on the process hash seed. Every loop
    over a set of terms or formulas whose order can reach an output goes
    through `by_serial`, so line counts and reported extremal terms are the
    same in every run.
    """
    return _serial[x]


def by_serial(items):
    return sorted(items, key=serial)


def C0():
    return _I(_term_pool, ("0",))


def C1():
    return _I(_term_pool, ("1",))


def V(name: str):
    return _I(_term_pool, ("v", name))


def Add(a, b):
    return _I(_term_pool, ("+", a, b))


def Log(a):
    return _I(_term_pool, ("log", a))


def F(a):
    return _I(_term_pool, ("f", a))


def Bot():
    return _I(_form_pool, ("bot",))


def Eq(a, b):
    return _I(_form_pool, ("=", a, b))


def Le(a, b):
    return _I(_form_pool, ("<=", a, b))


def And(a, b):
    return _I(_form_pool, ("and", a, b))


def Imp(a, b):
    return _I(_form_pool, ("imp", a, b))


def All(x, a):
    return _I(_form_pool, ("all", x, a))


def Ex(x, a):
    return _I(_form_pool, ("ex", x, a))


def Neg(a):
    return Imp(a, Bot())


def Ne(a, b):
    return Neg(Eq(a, b))


def Lt(a, b):
    """s < t  is  s ≤ t ∧ s ≠ t, with s ≠ t written (s = t) → ⊥."""
    return And(Le(a, b), Ne(a, b))


ZERO, ONE = C0(), C1()


def free_term(t, acc=None, seen=None):
    """Variable names free in t.

    Shared subterms (u(k) = u(k-1)+u(k-1)) are walked once, on an explicit
    stack. A recursive walk of that DAG is a tree of size 2^k and depth k.
    """
    if acc is None:
        acc = set()
    if seen is None:
        seen = set()
    stack = [t]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen.add(cur)
        k = cur[0]
        if k == "v":
            acc.add(cur[1])
        elif k == "+":
            stack.append(cur[2])
            stack.append(cur[1])
        elif k in ("log", "f"):
            stack.append(cur[1])
    return acc


def free_form(f, bound=None, acc=None):
    if acc is None:
        acc = set()
    if bound is None:
        bound = frozenset()
    k = f[0]
    if k == "bot":
        return acc
    if k in ("=", "<="):
        for name in free_term(f[1]) | free_term(f[2]):
            if name not in bound:
                acc.add(name)
        return acc
    if k in ("and", "imp"):
        free_form(f[1], bound, acc)
        free_form(f[2], bound, acc)
        return acc
    if k in ("all", "ex"):
        free_form(f[2], bound | {f[1]}, acc)
        return acc
    raise ValueError(k)


def subst_term(t, var, rep):
    k = t[0]
    if k == "v":
        return rep if t[1] == var else t
    if k in ("0", "1"):
        return t
    if k == "+":
        return Add(subst_term(t[1], var, rep), subst_term(t[2], var, rep))
    if k == "log":
        return Log(subst_term(t[1], var, rep))
    if k == "f":
        return F(subst_term(t[1], var, rep))
    raise ValueError(k)


def _fresh(base, forbidden):
    i = 0
    name = base
    while name in forbidden:
        i += 1
        name = f"{base}_{i}"
    return name


def subst_form(f, var, rep):
    """Capture-avoiding substitution of a term for a variable."""
    k = f[0]
    if k == "bot":
        return f
    if k in ("=", "<="):
        return _I(_form_pool, (k, subst_term(f[1], var, rep), subst_term(f[2], var, rep)))
    if k == "and":
        return And(subst_form(f[1], var, rep), subst_form(f[2], var, rep))
    if k == "imp":
        return Imp(subst_form(f[1], var, rep), subst_form(f[2], var, rep))
    if k in ("all", "ex"):
        bv = f[1]
        body = f[2]
        if bv == var:
            return f
        rep_free = free_term(rep)
        if bv in rep_free:
            forbidden = rep_free | free_form(body) | {var}
            fresh = _fresh(bv, forbidden)
            body = subst_form(body, bv, V(fresh))
            bv = fresh
        return _I(_form_pool, (k, bv, subst_form(body, var, rep)))
    raise ValueError(k)


_VAL = {}


def val(t):
    """Standard value of a closed term.

    u(k) is the DAG Add(u(k-1), u(k-1)). A recursive walk of both children
    takes 2^k steps and  k frames. This walk is linear in the DAG and uses
    an explicit stack.
    """
    hit = _VAL.get(t)
    if hit is not None:
        return hit
    stack = [(t, False)]
    while stack:
        cur, ready = stack.pop()
        if cur in _VAL:
            continue
        k = cur[0]
        if k == "0":
            _VAL[cur] = 0
        elif k == "1":
            _VAL[cur] = 1
        elif k == "+":
            if ready:
                _VAL[cur] = _VAL[cur[1]] + _VAL[cur[2]]
            else:
                stack.append((cur, True))
                stack.append((cur[2], False))
                stack.append((cur[1], False))
        elif k == "log":
            if ready:
                v = _VAL[cur[1]]
                _VAL[cur] = 0 if v <= 0 else v.bit_length() - 1
            else:
                stack.append((cur, True))
                stack.append((cur[1], False))
        elif k == "f":
            if ready:
                _VAL[cur] = _VAL[cur[1]] * 2
            else:
                stack.append((cur, True))
                stack.append((cur[1], False))
        else:
            raise ValueError("open term")
    return _VAL[t]


@lru_cache(maxsize=None)
def lam(t):
    k = t[0]
    if k in ("0", "1", "v"):
        return 1
    if k == "+":
        return lam(t[1]) + lam(t[2])
    return lam(t[1])


@lru_cache(maxsize=None)
def alpha(t):
    k = t[0]
    if k in ("0", "1", "v"):
        return 1
    if k == "+":
        return alpha(t[1]) + alpha(t[2]) + 1
    return alpha(t[1]) + 1


@lru_cache(maxsize=None)
def pi(t):
    k = t[0]
    if k in ("0", "1", "v"):
        return 1
    if k == "+":
        return pi(t[1]) + pi(t[2]) + 3
    return pi(t[1]) + 3


def subterms(t, acc=None):
    if acc is None:
        acc = set()
    if t in acc:
        return acc
    acc.add(t)
    k = t[0]
    if k == "+":
        subterms(t[1], acc)
        subterms(t[2], acc)
    elif k in ("log", "f"):
        subterms(t[1], acc)
    return acc


def form_terms(f, acc=None):
    if acc is None:
        acc = set()
    k = f[0]
    if k == "bot":
        return acc
    if k in ("=", "<="):
        subterms(f[1], acc)
        subterms(f[2], acc)
        return acc
    if k in ("and", "imp"):
        form_terms(f[1], acc)
        form_terms(f[2], acc)
        return acc
    if k in ("all", "ex"):
        form_terms(f[2], acc)
        return acc
    raise ValueError(k)


@lru_cache(maxsize=None)
def nu(n: int):
    """Unary numeral ν(n) = ((0+1)+1)+…+1 with n successors. Value n."""
    t = ZERO
    for _ in range(n):
        t = Add(t, ONE)
    return t


@lru_cache(maxsize=None)
def u_pow(k: int):
    """u(0) = 1, u(k+1) = u(k)+u(k). Value 2^k."""
    t = ONE
    for _ in range(k):
        t = Add(t, t)
    return t


@lru_cache(maxsize=None)
def fpow(k: int):
    """f^k(1). Value 2^k."""
    t = ONE
    for _ in range(k):
        t = F(t)
    return t


def pp_term(t):
    k = t[0]
    if k == "0":
        return "0"
    if k == "1":
        return "1"
    if k == "v":
        return t[1]
    if k == "+":
        return f"({pp_term(t[1])}+{pp_term(t[2])})"
    if k == "log":
        return f"log({pp_term(t[1])})"
    if k == "f":
        return f"f({pp_term(t[1])})"
    return "?"


def pp_form(f, depth=0):
    if depth > 12:
        return "…"
    k = f[0]
    if k == "bot":
        return "⊥"
    if k == "=":
        return f"{pp_term(f[1])}={pp_term(f[2])}"
    if k == "<=":
        return f"{pp_term(f[1])}≤{pp_term(f[2])}"
    if k == "and":
        return f"({pp_form(f[1], depth+1)} ∧ {pp_form(f[2], depth+1)})"
    if k == "imp":
        if f[2] == Bot():
            return f"¬{pp_form(f[1], depth+1)}"
        return f"({pp_form(f[1], depth+1)} → {pp_form(f[2], depth+1)})"
    if k == "all":
        return f"∀{f[1]}.{pp_form(f[2], depth+1)}"
    if k == "ex":
        return f"∃{f[1]}.{pp_form(f[2], depth+1)}"
    return "?"


# ---------------------------------------------------------------------------
# Defined predicates. Bound variable is always y, so the argument term must
# not contain y free. Numerals and the variable x are safe.
# ---------------------------------------------------------------------------

Y, X, A, B, Z = "y", "x", "a", "b", "z"


def M(t):
    return Ex(Y, And(Ne(V(Y), ZERO), Le(t, Log(V(Y)))))


def S(t):
    return Ex(Y, Le(t, Log(Log(V(Y)))))


def matrix_M(t):
    return And(Ne(V(Y), ZERO), Le(t, Log(V(Y))))


def matrix_S(t):
    return Le(t, Log(Log(V(Y))))


# ---------------------------------------------------------------------------
# Natural deduction. Nodes are interned tuples.
# Open assumptions: dict label -> formula, computed by the checker.
# ---------------------------------------------------------------------------

class NDError(Exception):
    pass


_nd_pool: dict = {}


def ND(key):
    return _I(_nd_pool, key)


def nd_hyp(label, formula):
    return ND(("hyp", label, formula))


def nd_ax(name, formula):
    return ND(("ax", name, formula))


def nd_andI(p, q):
    return ND(("andI", p, q))


def nd_andEl(p):
    return ND(("andEl", p))


def nd_andEr(p):
    return ND(("andEr", p))


def nd_impI(label, antecedent, child):
    return ND(("impI", label, antecedent, child))


def nd_impE(major, minor):
    return ND(("impE", major, minor))


def nd_allI(var, child):
    return ND(("allI", var, child))


def nd_allE(child, term):
    return ND(("allE", child, term))


def nd_exI(var, witness, child, conclusion):
    return ND(("exI", var, witness, child, conclusion))


def nd_exE(major, minor, var, label):
    return ND(("exE", major, minor, var, label))


def nd_botE(child, conclusion):
    return ND(("botE", child, conclusion))


def nd_botC(label, conclusion, child):
    return ND(("botC", label, conclusion, child))


def nd_refl(term):
    return ND(("refl", term))


def nd_sym(child):
    return ND(("sym", child))


def nd_trans(p, q):
    return ND(("trans", p, q))


def nd_addCong(p, q):
    return ND(("addCong", p, q))


def nd_logCong(p):
    return ND(("logCong", p))


def nd_fCong(p):
    return ND(("fCong", p))


def nd_leL(eq, le):
    """From t = s and t ≤ u infer s ≤ u."""
    return ND(("leL", eq, le))


def nd_leR(eq, le):
    """From t = s and u ≤ t infer u ≤ s."""
    return ND(("leR", eq, le))


def nd_eqL(eq, other):
    """From t = s and t = u infer s = u."""
    return ND(("eqL", eq, other))


def nd_eqR(eq, other):
    """From t = s and u = t infer u = s."""
    return ND(("eqR", eq, other))


def nd_neqCong(eq, neq):
    """From t = s and (t = r → ⊥) infer (s = r → ⊥). Neutral: not an I/E pair."""
    return ND(("neqCong", eq, neq))


def _merge(a, b):
    out = dict(a)
    for k, v in b.items():
        if k in out and out[k] != v:
            raise NDError(f"label {k} used for two formulas")
        out[k] = v
    return out


def _drop(opens, label, expected=None):
    out = dict(opens)
    if label in out:
        if expected is not None and out[label] != expected:
            raise NDError(
                f"discharged label {label} has {pp_form(out[label])}, expected {pp_form(expected)}"
            )
        del out[label]
    return out


_CHECK = {}


def check_nd(node):
    """Return (formula, open_assumptions, axiom_names). Raise NDError if ill-formed.

    Does not test normality; see normal_failures.
    """
    hit = _CHECK.get(node)
    if hit is not None:
        if isinstance(hit, Exception):
            raise hit
        return hit
    try:
        result = _check_nd(node)
    except NDError as e:
        _CHECK[node] = e
        raise
    _CHECK[node] = result
    return result


def _check_nd(node):
    r = node[0]
    if r == "hyp":
        _, label, formula = node
        return formula, {label: formula}, frozenset()
    if r == "ax":
        _, name, formula = node
        return formula, {}, frozenset([name])
    if r == "andI":
        _, p, q = node
        fp, op, ap = check_nd(p)
        fq, oq, aq = check_nd(q)
        return And(fp, fq), _merge(op, oq), ap | aq
    if r == "andEl":
        _, p = node
        fp, op, ap = check_nd(p)
        if fp[0] != "and":
            raise NDError("∧E left on non-conjunction")
        return fp[1], op, ap
    if r == "andEr":
        _, p = node
        fp, op, ap = check_nd(p)
        if fp[0] != "and":
            raise NDError("∧E right on non-conjunction")
        return fp[2], op, ap
    if r == "impI":
        _, label, antecedent, child = node
        fc, oc, ac = check_nd(child)
        oc = _drop(oc, label, antecedent)
        return Imp(antecedent, fc), oc, ac
    if r == "impE":
        _, major, minor = node
        fm, om, am = check_nd(major)
        fn, on, an = check_nd(minor)
        if fm[0] != "imp":
            raise NDError("→E major is not an implication")
        if fm[1] != fn:
            raise NDError(
                f"→E mismatch: antecedent {pp_form(fm[1])} vs minor {pp_form(fn)}"
            )
        return fm[2], _merge(om, on), am | an
    if r == "allI":
        _, var, child = node
        fc, oc, ac = check_nd(child)
        for lab, form in oc.items():
            if var in free_form(form):
                raise NDError(f"∀I eigenvariable {var} free in open assumption {lab}")
        return All(var, fc), oc, ac
    if r == "allE":
        _, child, term = node
        fc, oc, ac = check_nd(child)
        if fc[0] != "all":
            raise NDError("∀E on non-universal")
        return subst_form(fc[2], fc[1], term), oc, ac
    if r == "exI":
        _, var, witness, child, conclusion = node
        fc, oc, ac = check_nd(child)
        if conclusion[0] != "ex" or conclusion[1] != var:
            raise NDError("∃I conclusion is not ∃var")
        expect = subst_form(conclusion[2], var, witness)
        if fc != expect:
            raise NDError(
                f"∃I witness mismatch:\n  got {pp_form(fc)}\n  expected {pp_form(expect)}"
            )
        return conclusion, oc, ac
    if r == "exE":
        _, major, minor, var, label = node
        fm, om, am = check_nd(major)
        fn, on, an = check_nd(minor)
        if fm[0] != "ex":
            raise NDError("∃E major is not existential")
        if fm[1] != var:
            raise NDError("∃E variable does not match the major formula")
        matrix = fm[2]
        if label not in on or on[label] != matrix:
            # Vacuous use is refused: the eigenvariable proof must actually
            # open the matrix. (Vacuous ∃E is a detour-like simplification.)
            raise NDError("∃E minor does not open the matrix at the given label")
        on = _drop(on, label, matrix)
        if var in free_form(fn):
            raise NDError("∃E eigenvariable free in the conclusion")
        for lab, form in on.items():
            if var in free_form(form):
                raise NDError(f"∃E eigenvariable free in open assumption {lab}")
        for lab, form in om.items():
            if var in free_form(form):
                raise NDError(f"∃E eigenvariable free in a major-premise assumption {lab}")
        return fn, _merge(om, on), am | an
    if r == "botE":
        _, child, conclusion = node
        fc, oc, ac = check_nd(child)
        if fc != Bot():
            raise NDError("⊥E from a non-⊥")
        return conclusion, oc, ac
    if r == "botC":
        _, label, conclusion, child = node
        fc, oc, ac = check_nd(child)
        if fc != Bot():
            raise NDError("⊥c from a non-⊥")
        expect = Neg(conclusion)
        if label not in oc or oc[label] != expect:
            raise NDError("⊥c does not discharge ¬(conclusion)")
        oc = _drop(oc, label, expect)
        return conclusion, oc, ac
    if r == "refl":
        _, term = node
        return Eq(term, term), {}, frozenset()
    if r == "sym":
        _, child = node
        fc, oc, ac = check_nd(child)
        if fc[0] != "=":
            raise NDError("sym on non-equation")
        return Eq(fc[2], fc[1]), oc, ac
    if r == "trans":
        _, p, q = node
        fp, op, ap = check_nd(p)
        fq, oq, aq = check_nd(q)
        if fp[0] != "=" or fq[0] != "=":
            raise NDError("trans on non-equation")
        if fp[2] != fq[1]:
            raise NDError("trans endpoints do not meet")
        return Eq(fp[1], fq[2]), _merge(op, oq), ap | aq
    if r == "addCong":
        _, p, q = node
        fp, op, ap = check_nd(p)
        fq, oq, aq = check_nd(q)
        if fp[0] != "=" or fq[0] != "=":
            raise NDError("addCong on non-equation")
        return Eq(Add(fp[1], fq[1]), Add(fp[2], fq[2])), _merge(op, oq), ap | aq
    if r == "logCong":
        _, p = node
        fp, op, ap = check_nd(p)
        if fp[0] != "=":
            raise NDError("logCong on non-equation")
        return Eq(Log(fp[1]), Log(fp[2])), op, ap
    if r == "fCong":
        _, p = node
        fp, op, ap = check_nd(p)
        if fp[0] != "=":
            raise NDError("fCong on non-equation")
        return Eq(F(fp[1]), F(fp[2])), op, ap
    if r == "leL":
        _, eq, le = node
        fe, oe, ae = check_nd(eq)
        fl, ol, al = check_nd(le)
        if fe[0] != "=" or fl[0] != "<=":
            raise NDError("leL types")
        if fl[1] != fe[1]:
            raise NDError("leL: inequality does not start with the equated term")
        return Le(fe[2], fl[2]), _merge(oe, ol), ae | al
    if r == "leR":
        _, eq, le = node
        fe, oe, ae = check_nd(eq)
        fl, ol, al = check_nd(le)
        if fe[0] != "=" or fl[0] != "<=":
            raise NDError("leR types")
        if fl[2] != fe[1]:
            raise NDError("leR: inequality does not end with the equated term")
        return Le(fl[1], fe[2]), _merge(oe, ol), ae | al
    if r == "eqL":
        _, eq, other = node
        fe, oe, ae = check_nd(eq)
        fo, oo, ao = check_nd(other)
        if fe[0] != "=" or fo[0] != "=":
            raise NDError("eqL types")
        if fo[1] != fe[1]:
            raise NDError("eqL mismatch")
        return Eq(fe[2], fo[2]), _merge(oe, oo), ae | ao
    if r == "eqR":
        _, eq, other = node
        fe, oe, ae = check_nd(eq)
        fo, oo, ao = check_nd(other)
        if fe[0] != "=" or fo[0] != "=":
            raise NDError("eqR types")
        if fo[2] != fe[1]:
            raise NDError("eqR mismatch")
        return Eq(fo[1], fe[2]), _merge(oe, oo), ae | ao
    if r == "neqCong":
        _, eq, neq = node
        fe, oe, ae = check_nd(eq)
        fn, on, an = check_nd(neq)
        if fe[0] != "=":
            raise NDError("neqCong equality")
        # (t = r) → ⊥   with t = fe[1], replaced by fe[2]
        if fn[0] != "imp" or fn[2] != Bot() or fn[1][0] != "=":
            raise NDError("neqCong expects (t = r) → ⊥")
        if fn[1][1] != fe[1]:
            raise NDError("neqCong term mismatch")
        return Neg(Eq(fe[2], fn[1][2])), _merge(oe, on), ae | an
    raise NDError(f"unknown rule {r}")


_ELIM_INTRO = {
    "andEl": "andI",
    "andEr": "andI",
    "impE": "impI",
    "allE": "allI",
    "exE": "exI",
}

_MAJOR = {
    "andEl": lambda n: n[1],
    "andEr": lambda n: n[1],
    "impE": lambda n: n[1],
    "allE": lambda n: n[1],
    "exE": lambda n: n[1],
}


def _minor_of_exE(node):
    return node[2]


def segment_origin(node):
    """Walk back through ∃E (same formula copied from the minor premise).

    Returns ('intro', rule) or ('perm', rule) or ('ok', rule).
    """
    seen = 0
    while node[0] == "exE" and seen < 10_000:
        node = _minor_of_exE(node)
        seen += 1
    r = node[0]
    if r in ("andI", "impI", "allI", "exI"):
        return "intro", r
    if r in ("botE", "botC"):
        return "perm", r
    return "ok", r


def normal_failures(node, acc=None, seen=None):
    """Prawitz maximal segments, plus ⊥c/⊥E sitting as the major premise of an E-rule.

    ⊥c itself may conclude a complex formula (as in Sazonov's printed threshold
    argument). It is illegal only when that conclusion is then the major premise
    of an elimination — that is a permutation conversion, and it is not normal.
    Equality rules are neutral and are never introductions.

    Shared DAG nodes are walked once. The failure, if any, sits on the node
    itself, so skipping a second visit cannot hide one.
    """
    if acc is None:
        acc = []
    if seen is None:
        seen = set()
    if node in seen:
        return acc
    seen.add(node)
    r = node[0]
    if r in _MAJOR:
        origin_kind, origin_rule = segment_origin(_MAJOR[r](node))
        if origin_kind == "intro" and origin_rule == _ELIM_INTRO[r]:
            acc.append(f"maximal segment at {r} fed by {origin_rule}")
        elif origin_kind == "perm":
            acc.append(f"permutative {origin_rule} as major premise of {r}")
    for c in _children(node):
        normal_failures(c, acc, seen)
    return acc


def _children(node):
    """Subderivations only. Payloads that are variables, terms, or formulas are not children.

    allI is (allI, var, child). botE is (botE, child, conclusion). botC is
    (botC, label, conclusion, child). Swapping those slots makes the walker
    treat the eigenvariable name as a derivation.
    """
    r = node[0]
    if r in ("hyp", "ax", "refl"):
        return ()
    if r in ("andEl", "andEr", "sym", "logCong", "fCong", "allE", "botE"):
        return (node[1],)
    if r == "allI":
        return (node[2],)
    if r in ("andI", "impE", "trans", "addCong", "leL", "leR", "eqL", "eqR", "neqCong"):
        return (node[1], node[2])
    if r == "impI":
        return (node[3],)
    if r == "exI":
        return (node[3],)
    if r == "exE":
        return (node[1], node[2])
    if r == "botC":
        return (node[3],)
    raise NDError(f"no child dispatch for {r!r}")


def derivation_terms(node, acc=None, seen=None):
    if acc is None:
        acc = set()
    if seen is None:
        seen = set()
    if node in seen:
        return acc
    seen.add(node)
    r = node[0]
    if r == "hyp":
        form_terms(node[2], acc)
    elif r == "ax":
        form_terms(node[2], acc)
    elif r == "refl":
        subterms(node[1], acc)
    elif r == "allE":
        subterms(node[2], acc)
    elif r == "exI":
        subterms(node[2], acc)
        form_terms(node[4], acc)
    elif r == "impI":
        form_terms(node[2], acc)
    elif r == "botE":
        form_terms(node[2], acc)
    elif r == "botC":
        form_terms(node[2], acc)
    # formulas on children are collected when children are visited; also collect
    # the conclusion by checking, so rewritten formulas are seen.
    for c in _children(node):
        derivation_terms(c, acc, seen)
    formula, _, _ = check_nd(node)
    form_terms(formula, acc)
    return acc


def dag_nodes(node, seen=None):
    if seen is None:
        seen = set()
    if node in seen:
        return seen
    seen.add(node)
    for c in _children(node):
        dag_nodes(c, seen)
    return seen


def tree_nodes(node, memo=None):
    """Unfolded tree size. A shared child is counted once per incoming edge."""
    if memo is None:
        memo = {}
    hit = memo.get(node)
    if hit:
        return hit
    # 0 marks "in progress" so a cycle cannot diverge; derivations are acyclic.
    memo[node] = 0
    total = 1 + sum(tree_nodes(c, memo) for c in _children(node))
    memo[node] = total
    return total


def max_sizes(node):
    terms = derivation_terms(node)
    if not terms:
        return {"lambda": 0, "alpha": 0, "pi": 0}
    return {
        "lambda": max(lam(t) for t in terms),
        "alpha": max(alpha(t) for t in terms),
        "pi": max(pi(t) for t in terms),
    }


def summarise(name, node, expect_formula, allowed_axioms):
    formula, opens, axioms = check_nd(node)
    failures = normal_failures(node)
    if formula != expect_formula:
        raise NDError(
            f"{name}: conclusion {pp_form(formula)} != expected {pp_form(expect_formula)}"
        )
    if opens:
        raise NDError(
            f"{name}: open assumptions remain: "
            + ", ".join(f"{k}:{pp_form(v)}" for k, v in opens.items())
        )
    extra = set(axioms) - set(allowed_axioms)
    if extra:
        raise NDError(f"{name}: unexpected axioms {extra}")
    if failures:
        raise NDError(f"{name}: not normal:\n  " + "\n  ".join(failures[:12]))
    dag = len(dag_nodes(node))
    tree = tree_nodes(node)
    sizes = max_sizes(node)
    return {
        "name": name,
        "formula": pp_form(formula),
        "dag_lines": dag,
        "tree_nodes": tree,
        "lambda": sizes["lambda"],
        "alpha": sizes["alpha"],
        "pi": sizes["pi"],
        "axioms": sorted(axioms),
        "normal": True,
        "open": 0,
    }
