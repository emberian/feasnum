#!/usr/bin/env python3
"""A checker that counts, and the classical contradiction written out.

Stdlib only.  Run:  python3 artifact/feas.py          (table of derivations)
                    python3 artifact/feas.py --teeth  (the checker must reject these)

Object logic: first-order minimal logic with ->, forall, bottom, = as a
predicate, over terms built from 0, S, +, exp (exp(x) is 2^x).  not A is A -> bot.

A derivation is a DAG of Thm nodes.  A Thm is `hyps |- concl` and can only be
made by the six rule functions below (assume, axiom, impI, impE, allI, allE).
Every measure is computed from the DAG after the fact; nothing is trusted from
the generator.  See THEORY.md for the axioms and for what each column means.
"""
import math
import sys

sys.setrecursionlimit(1000000)

# ------------------------------------------------------------ syntax, hash-consed

class N:
    """Term or formula.  Interned: structural equality is identity."""
    __slots__ = ("tag", "name", "args", "size", "nq", "hasF", "fv", "tmax")
    def __repr__(self):
        return show(self)

_table = {}
def mk(tag, name, args):
    key = (tag, name, tuple(id(a) for a in args))
    n = _table.get(key)
    if n is None:
        n = N()
        n.tag, n.name, n.args = tag, name, tuple(args)
        n.size = 1 + sum(a.size for a in args)              # symbols, as a tree
        n.nq = (1 if tag == "all" else 0) + sum(a.nq for a in args)
        n.hasF = tag == "F" or any(a.hasF for a in args)
        fv = frozenset().union(*[a.fv for a in args]) if args else frozenset()
        if tag == "var":
            fv = frozenset([name])
        if tag == "all":
            fv = fv - {name}
        n.fv = fv
        if tag in ("var", "fn"):
            n.tmax = n.size                                  # a term: its own size
        else:
            n.tmax = max([a.tmax for a in args], default=0)  # largest term inside
        _table[key] = n
    return n

def Var(x):        return mk("var", x, ())
def Fn(f, *a):     return mk("fn", f, a)
def F(t):          return mk("F", None, (t,))
def Eq(s, t):      return mk("eq", None, (s, t))
def Imp(a, b):     return mk("imp", None, (a, b))
def All(x, a):     return mk("all", x, (a,))
BOT = mk("bot", None, ())
ZERO = Fn("0")
def S(t):          return Fn("S", t)
def Add(s, t):     return Fn("+", s, t)
def Exp(t):        return Fn("exp", t)
def Not(a):        return Imp(a, BOT)

def show(n):
    t = n.tag
    if t == "var": return n.name
    if t == "fn":
        if n.name == "0": return "0"
        if n.name == "+": return "(%s+%s)" % (show(n.args[0]), show(n.args[1]))
        if n.name == "exp": return "2^%s" % show(n.args[0])
        return "%s%s" % (n.name, show(n.args[0]))
    if t == "F": return "F(%s)" % show(n.args[0])
    if t == "eq": return "%s=%s" % (show(n.args[0]), show(n.args[1]))
    if t == "imp": return "(%s -> %s)" % (show(n.args[0]), show(n.args[1]))
    if t == "all": return "A%s.%s" % (n.name, show(n.args[0]))
    return "bot"

class Capture(Exception):
    pass

_subst = {}
def subst(n, x, t):
    """n[t/x].  Refuses variable capture instead of renaming."""
    if x not in n.fv:
        return n
    key = (id(n), x, id(t))
    r = _subst.get(key)
    if r is not None:
        return r
    if n.tag == "var":
        r = t
    elif n.tag == "all":
        if n.name in t.fv:
            raise Capture("substituting %s for %s under binder %s" % (show(t), x, n.name))
        r = All(n.name, subst(n.args[0], x, t))
    else:
        r = mk(n.tag, n.name, [subst(a, x, t) for a in n.args])
    _subst[key] = r
    return r

# ------------------------------------------------------------ the kernel

class Reject(Exception):
    pass

class Thm:
    __slots__ = ("hyps", "concl", "rule", "prem", "info")

_KEY = object()
def _thm(hyps, concl, rule, prem=(), info=None, _key=None):
    if _key is not _KEY:
        raise Reject("theorems are made by rules only")
    th = Thm()
    th.hyps, th.concl, th.rule, th.prem, th.info = hyps, concl, rule, prem, info
    return th

class Theory:
    def __init__(self, axioms):
        self.axioms = dict(axioms)          # name -> closed formula
        for name, a in self.axioms.items():
            if a.fv:
                raise Reject("axiom %s is not closed" % name)
        self._ax = {}
    def axiom(self, name):
        if name not in self.axioms:
            raise Reject("no axiom %s" % name)
        if name not in self._ax:            # one DAG node per axiom
            self._ax[name] = _thm(frozenset(), self.axioms[name], "axiom", (), name, _KEY)
        return self._ax[name]

def assume(a):
    return _thm(frozenset([a]), a, "assume", (), None, _KEY)

def impI(th, a):
    return _thm(th.hyps - {a}, Imp(a, th.concl), "impI", (th,), None, _KEY)

def impE(th_ab, th_a):
    c = th_ab.concl
    if c.tag != "imp":
        raise Reject("impE: major premise is not an implication")
    if c.args[0] is not th_a.concl:         # the identification of A with A'
        raise Reject("impE: antecedent and minor premise differ")
    return _thm(th_ab.hyps | th_a.hyps, c.args[1], "impE", (th_ab, th_a), None, _KEY)

def allI(th, x):
    for h in th.hyps:
        if x in h.fv:
            raise Reject("allI: %s is free in a hypothesis" % x)
    return _thm(th.hyps, All(x, th.concl), "allI", (th,), None, _KEY)

def allE(th, t):
    c = th.concl
    if c.tag != "all":
        raise Reject("allE: premise is not universal")
    if t.tag not in ("var", "fn"):
        raise Reject("allE: not a term")
    try:
        body = subst(c.args[0], c.name, t)
    except Capture as e:
        raise Reject("allE: " + str(e))
    return _thm(th.hyps, body, "allE", (th,), t, _KEY)

# ------------------------------------------------------------ measures

def measure(root, step_axiom="Step0"):
    """All counts for the derivation ending in `root`.

    lines      distinct Thm nodes (a proof as a DAG: a lemma is written once)
    tree       nodes when the DAG is unfolded to a tree (Parikh's tree form;
               Dragalin 1985's v(pi); Esenin-Volpin 1961's l_0)
    lf         distinct conclusion formulas containing F (Orevkov 1990's l_F[D])
    n_dag/n    uses of the axiom F(x)->F(Sx): DAG nodes reached / tree occurrences
    k_dag/k    DAG / tree occurrences of allE whose quantified body contains F,
               not counting substitution into an axiom (dual of Parikh's c(P))
    r_raw      largest number of quantifiers strictly inside such a body
               (Parikh's Definition 2.3 as literally printed; fails when k > 0
               and bodies are quantifier-free, see refute_boolos_chain)
    r          largest number of quantifiers in the quantified formula itself
               (1 + body.nq at allE, matching Hilbert-Bernays epsilon-rank >= 1)
    term       largest term occurring anywhere in a line (Sazonov's term size)
    sym_dag    total symbols of the conclusions of the DAG lines (formulas as trees)
    fmax       largest conclusion, in symbols
    detours    DAG nodes where an I-rule conclusion is the major premise of the
               matching E-rule (0 means normal in the sense needed for ->, forall)
    collate    total symbols compared by impE when it identifies A with A'
               (what the checker would spend if identity were not a pointer test)
    """
    order, seen = [], set()
    stack = [(root, False)]
    while stack:
        th, done = stack.pop()
        if done:
            order.append(th)
            continue
        if id(th) in seen:
            continue
        seen.add(id(th))
        stack.append((th, True))
        for p in th.prem:
            stack.append((p, False))
    tree, n, k, axinst, lf_seen = {}, {}, {}, set(), set()
    r = r_raw = term = sym = fmax = detours = collate = n_dag = k_dag = 0
    for th in order:
        t = 1 + sum(tree[id(p)] for p in th.prem)
        nn = sum(n[id(p)] for p in th.prem)
        kk = sum(k[id(p)] for p in th.prem)
        if th.concl.hasF:
            lf_seen.add(id(th.concl))
        if th.rule == "axiom":
            axinst.add(id(th))
            if th.info == step_axiom:
                nn += 1
        if th.rule == "allE":
            body = th.prem[0].concl.args[0]
            if id(th.prem[0]) in axinst:
                axinst.add(id(th))
            elif body.hasF:
                kk += 1
                k_dag += 1
                r_raw = max(r_raw, body.nq)
                r = max(r, th.prem[0].concl.nq)
            term = max(term, th.info.size)
            if th.prem[0].rule == "allI":
                detours += 1
            if th.prem[0].rule == "axiom" and th.prem[0].info == step_axiom:
                n_dag += 1
        if th.rule == "impE":
            collate += th.prem[1].concl.size
            if th.prem[0].rule == "impI":
                detours += 1
        tree[id(th)], n[id(th)], k[id(th)] = t, nn, kk
        sym += th.concl.size
        fmax = max(fmax, th.concl.size)
        term = max(term, th.concl.tmax)
    # Parikh counts occurrences of the axiom in tree form; an occurrence of the
    # closed axiom followed by allE is one use.
    return dict(lines=len(order), tree=tree[id(root)], lf=len(lf_seen),
                n=n[id(root)], n_dag=n_dag, k=k[id(root)], k_dag=k_dag,
                r_raw=r_raw, r=r, term=term, sym_dag=sym, fmax=fmax,
                detours=detours, collate=collate)

# ------------------------------------------------------------ the theory T1[theta]

def numeral(n):
    t = ZERO
    for _ in range(n):
        t = S(t)
    return t

def theta(h, n):
    """exp applied h times to the numeral n: value 2^2^...^n."""
    t = numeral(n)
    for _ in range(h):
        t = Exp(t)
    return t

def value(h, n, cap_bits=4096):
    v = n
    for _ in range(h):
        if v > cap_bits:
            return None
        v = 1 << v
    return v

x, y, a, b = Var("x"), Var("y"), Var("a"), Var("b")

def T1(th):
    return Theory({
        # Parikh 1971, Definition 2.2, clauses (i), (ii), (iii), (v):
        "Zero0": F(ZERO),
        "Step0": All("x", Imp(F(x), F(S(x)))),
        "Cong0": All("a", All("b", Imp(Eq(a, b), Imp(F(a), F(b))))),
        "NotTheta": Not(F(th)),
        # Universal sentences true in N, theorems of PA+ (Parikh's T) by fixed proofs:
        "SuccExp0": All("y", Eq(S(y), Add(y, Exp(ZERO)))),
        "ExpStep": All("y", All("x", Eq(Add(Add(y, Exp(x)), Exp(x)), Add(y, Exp(S(x)))))),
        "ZeroAdd": All("x", Eq(Add(ZERO, x), x)),
        "ExpCong": All("a", All("b", All("y",
                    Imp(Eq(a, b), Eq(Add(y, Exp(a)), Add(y, Exp(b))))))),
    })

def mp(*ths):
    r = ths[0]
    for t in ths[1:]:
        r = impE(r, t)
    return r

def inst(th, *ts):
    for t in ts:
        th = allE(th, t)
    return th

# ------------------------------------------------------------ derivation schemas

def refute_direct(T, n):
    """theta = numeral n.  n instances of Step0, n detachments.  No lemma."""
    th, t = T.axiom("Zero0"), ZERO
    for _ in range(n):
        th = mp(inst(T.axiom("Step0"), t), th)
        t = S(t)
    return mp(T.axiom("NotTheta"), th)

def iter_succ(m, t):
    for _ in range(m):
        t = S(t)
    return t

def refute_boolos_chain(T, m):
    """theta = S^(2^m) 0.  Tree-form implication chain L_0 -> L_1 -> ... -> L_m
    where L_j := forall x (F(x) -> F(S^(2^j) x)).  Uses Step0 once (n = 1),
    k = 2m + 1 quantifier eliminations on quantifier-free bodies (r_raw = 0,
    repaired r = 1), and no arithmetic axioms."""
    def L(j):
        return All("x", Imp(F(x), F(iter_succ(1 << j, x))))
    th = T.axiom("Step0")
    for j in range(m):
        lj = L(j)
        hL = assume(lj)
        hx = assume(F(x))
        p1 = mp(inst(hL, x), hx)
        p2 = mp(inst(hL, iter_succ(1 << j, x)), p1)
        step_imp = impI(allI(impI(p2, F(x)), "x"), lj)
        th = mp(step_imp, th)
    f_goal = mp(inst(th, ZERO), T.axiom("Zero0"))
    return mp(T.axiom("NotTheta"), f_goal)

def refute_unfolded(T, n):
    """theta = 2^(numeral n).  F never occurs under a quantifier that is
    instantiated at anything but a closed term, and no lemma is reused."""
    def up(j, t, th):                      # th : F(t)   ->   F(t + 2^j)
        if j == 0:
            s1 = mp(inst(T.axiom("Step0"), t), th)
            e = inst(T.axiom("SuccExp0"), t)
            return mp(inst(T.axiom("Cong0"), S(t), Add(t, Exp(ZERO))), e, s1)
        jm = numeral(j - 1)
        t1 = Add(t, Exp(jm))
        th1 = up(j - 1, t, th)
        th2 = up(j - 1, t1, th1)
        e = inst(T.axiom("ExpStep"), t, jm)
        return mp(inst(T.axiom("Cong0"), Add(t1, Exp(jm)), Add(t, Exp(numeral(j)))), e, th2)
    th = up(n, ZERO, T.axiom("Zero0"))
    e = inst(T.axiom("ZeroAdd"), Exp(numeral(n)))
    th = mp(inst(T.axiom("Cong0"), Add(ZERO, Exp(numeral(n))), Exp(numeral(n))), e, th)
    return mp(T.axiom("NotTheta"), th)

def refute_cuts(T, h, n):
    """theta = exp^h(numeral n).  h relativisations, n detachments at the top.

    I_0(x) := F(x);  I_{k+1}(x) := forall y_k (I_k(y_k) -> I_k(y_k + 2^x)).
    Each I_k contains 0 and is closed under successor (Zero_k, Step_k), respects
    equality (Cong_k), and I_{k+1}(x) -> I_k(2^x) (Down_k)."""
    def I(k, t):
        if k == 0:
            return F(t)
        yk = Var("y%d" % (k - 1))
        return All(yk.name, Imp(I(k - 1, yk), I(k - 1, Add(yk, Exp(t)))))
    zero, step, cong = T.axiom("Zero0"), T.axiom("Step0"), T.axiom("Cong0")
    down = []
    for k in range(h):
        u, v, w = Var("u%d" % k), Var("v%d" % k), Var("w%d" % k)
        yk = Var("y%d" % k)
        # Zero_{k+1}:  I_k(y) -> I_k(y + 2^0)
        hy = assume(I(k, yk))
        st = mp(inst(step, yk), hy)
        z1 = mp(inst(cong, S(yk), Add(yk, Exp(ZERO))), inst(T.axiom("SuccExp0"), yk), st)
        zero1 = allI(impI(z1, I(k, yk)), yk.name)
        # Step_{k+1}:  I_{k+1}(u) -> I_{k+1}(Su)
        hI = assume(I(k + 1, u))
        hy = assume(I(k, yk))
        p1 = mp(inst(hI, yk), hy)
        p2 = mp(inst(hI, Add(yk, Exp(u))), p1)
        p3 = mp(inst(cong, Add(Add(yk, Exp(u)), Exp(u)), Add(yk, Exp(S(u)))),
                inst(T.axiom("ExpStep"), yk, u), p2)
        step1 = allI(impI(allI(impI(p3, I(k, yk)), yk.name), I(k + 1, u)), u.name)
        # Cong_{k+1}:  v = w -> I_{k+1}(v) -> I_{k+1}(w)
        he = assume(Eq(v, w))
        hI = assume(I(k + 1, v))
        hy = assume(I(k, yk))
        q1 = mp(inst(hI, yk), hy)
        q2 = mp(inst(T.axiom("ExpCong"), v, w, yk), he)
        q3 = mp(inst(cong, Add(yk, Exp(v)), Add(yk, Exp(w))), q2, q1)
        cong1 = allI(impI(impI(allI(impI(q3, I(k, yk)), yk.name), I(k + 1, v)), Eq(v, w)), w.name)
        cong1 = allI(cong1, v.name)
        # Down_k:  I_{k+1}(u) -> I_k(2^u)
        hI = assume(I(k + 1, u))
        d1 = mp(inst(hI, ZERO), zero)
        d2 = mp(inst(cong, Add(ZERO, Exp(u)), Exp(u)), inst(T.axiom("ZeroAdd"), Exp(u)), d1)
        down.append(allI(impI(d2, I(k + 1, u)), u.name))
        zero, step, cong = zero1, step1, cong1
    th, t = zero, ZERO
    for _ in range(n):
        th = mp(inst(step, t), th)
        t = S(t)
    for k in reversed(range(h)):
        th = mp(inst(down[k], t), th)
        t = Exp(t)
    return mp(T.axiom("NotTheta"), th)

# ------------------------------------------------------------ Parikh's inequality

def tower_ge(lhs, rhs):
    """lhs, rhs are (levels, top): exp2 applied `levels` times to the integer top.
    Returns lhs >= rhs, exactly when both fit in 2^4096, by canonical form otherwise."""
    def canon(lv, top):
        v = float(top) if top < 1 << 1000 else None
        while v is None or v > 64:
            if v is None:
                v = float(top.bit_length())
            else:
                v = math.log2(v)
            lv += 1
        return (lv, v)
    def exact(lv, top):
        v = top
        for _ in range(lv):
            if v > 4096:
                return None
            v = 1 << v
        return v
    el, er = exact(*lhs), exact(*rhs)
    if el is not None and er is not None:
        return el >= er
    return canon(*(lhs if el is None else (0, el))) >= canon(*(rhs if er is None else (0, er)))

def parikh(m_tower, st):
    """Theorem 2.2a says: if  val(theta) > n * e*(r, k(k+1)/2)  then the closed
    F-free conclusion is already a theorem of T.  A refutation is a proof of the
    F-free closed formula bot, T is consistent, so every refutation must have
        n * e*(r, k(k+1)/2)  >=  val(theta).
    Returns (holds, description of the right-hand side)."""
    n, k, r = st["n"], st["k"], st["r"]
    # With k = 0 the printed bound n*e*(0,0) is 0 and the printed statement is
    # false (the direct refutation has k = 0, n = val(theta)).  The proof
    # multiplies the proof by a factor, which is 1 when nothing is eliminated.
    K = max(1, k * (k + 1) // 2)
    if r == 0:
        return tower_ge((0, n * K), m_tower), "%d*%d" % (n, K)
    # Exact when e*(r, K) fits in 2^4096; conservative (drops factor n >= 1) above 2^4096.
    if n == 0:
        return tower_ge((0, 0), m_tower), "0*e*(%d,%d)" % (r, K)
    v = K
    exact = True
    for _ in range(r):
        if v > 4096:
            exact = False
            break
        v = 1 << v
    if exact:
        return tower_ge((0, n * v), m_tower), "%d*e*(%d,%d)" % (n, r, K)
    return tower_ge((r, K), m_tower), "%d*e*(%d,%d)" % (n, r, K)

# ------------------------------------------------------------ report

def row(name, th_desc, m_tower, root):
    if root.hyps or root.concl is not BOT:
        raise Reject("not a closed derivation of bot")
    st = measure(root)
    ok, rhs = parikh(m_tower, st)
    print("%-22s %-12s %7d %9d %6d %6d %5d %3d %3d %6d %9d %7d %4d   %-18s %s" % (
        name, th_desc, st["lines"], st["tree"], st["lf"], st["n"], st["k"],
        st["r_raw"], st["r"], st["term"], st["sym_dag"], st["fmax"],
        st["detours"], rhs, "ok" if ok else "VIOLATED"))
    return st

def table():
    print("%-22s %-12s %7s %9s %6s %6s %5s %3s %3s %6s %9s %7s %4s   %-18s %s" % (
        "schema", "theta", "lines", "tree", "l_F", "n", "k", "r0", "r", "term",
        "symbols", "fmax", "det", "n*e*(r,k(k+1)/2)", ">= val(theta)?"))
    for n in (8, 64, 1024):
        th = theta(0, n)
        row("direct", "S^%d 0" % n, (0, n), refute_direct(T1(th), n))
    for m in (3, 6, 10):
        n = 1 << m
        th = theta(0, n)
        row("boolos chain", "S^%d 0" % n, (0, n), refute_boolos_chain(T1(th), m))
    for n in (4, 8, 12):
        th = theta(1, n)
        row("unfolded", "2^%d" % n, (1, n), refute_unfolded(T1(th), n))
    for n in (4, 8, 12, 64, 1000):
        th = theta(1, n)
        row("one cut level", "2^%d" % n, (1, n), refute_cuts(T1(th), 1, n))
    for h, n in ((2, 10), (3, 0), (5, 0), (8, 0), (12, 0), (16, 0)):
        th = theta(h, n)
        row("%d cut levels" % h, "exp^%d(%d)" % (h, n), (h, n), refute_cuts(T1(th), h, n))

def teeth():
    """Each of these must be rejected.  A checker that accepts any of them is wrong."""
    T = T1(theta(1, 4))
    bad = 0
    def must_reject(what, f):
        nonlocal bad
        try:
            f()
        except Reject as e:
            print("rejected  %-44s (%s)" % (what, e))
            return
        bad += 1
        print("ACCEPTED  %s" % what)
    must_reject("detach with the wrong minor premise",
                lambda: impE(inst(T.axiom("Step0"), S(ZERO)), T.axiom("Zero0")))
    must_reject("generalise over a variable free in a hypothesis",
                lambda: allI(assume(F(x)), "x"))
    must_reject("instantiate with capture",
                lambda: allE(allI(allI(impI(assume(Eq(x, y)), Eq(x, y)), "y"), "x"), y))
    must_reject("forge a theorem", lambda: _thm(frozenset(), BOT, "axiom"))
    must_reject("use an axiom that is not in the theory", lambda: T.axiom("Induction"))
    def short_refutation():                # one step short: F(S^3 0) against not F(S^4 0)
        Tn = T1(theta(0, 4))
        th, t = Tn.axiom("Zero0"), ZERO
        for _ in range(3):
            th = mp(inst(Tn.axiom("Step0"), t), th)
            t = S(t)
        return mp(Tn.axiom("NotTheta"), th)
    must_reject("refute with one successor step missing", short_refutation)
    def open_refutation():
        Tn = T1(theta(0, 1))
        r = mp(Tn.axiom("NotTheta"), assume(F(S(ZERO))))
        row("open", "S0", (0, 1), r)
    must_reject("count a derivation with an undischarged hypothesis", open_refutation)
    return bad

if __name__ == "__main__":
    if "--teeth" in sys.argv:
        sys.exit(1 if teeth() else 0)
    table()
