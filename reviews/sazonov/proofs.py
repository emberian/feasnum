"""Explicit normal derivations for Sazonov's Facts 3, 4 and 5.

FEAS₀ is the fourteen universal sentences in AXIOMS. Each is true in ℕ.
1 ≠ 0 is not an axiom: it is derived from ADD_ZERO_L and SUCC_NZ.
FEAS is FEAS₀ plus the Main Axiom, false in ℕ precisely on arguments ≥ 2^1024.
Fact 3 adds the doubling symbol f.
"""

from __future__ import annotations

from feaslib import (
    A,
    B,
    ONE,
    X,
    Y,
    Z,
    ZERO,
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
    Lt,
    M,
    NDError,
    Ne,
    Neg,
    S,
    V,
    check_nd,
    fpow,
    nu,
    pp_form,
    u_pow,
    val,
    nd_addCong,
    nd_allE,
    nd_allI,
    nd_andEl,
    nd_andEr,
    nd_andI,
    nd_ax,
    nd_botC,
    nd_eqL,
    nd_exE,
    nd_exI,
    nd_fCong,
    nd_hyp,
    nd_impE,
    nd_impI,
    nd_leL,
    nd_leR,
    nd_logCong,
    nd_neqCong,
    nd_refl,
    nd_sym,
    nd_trans,
)


def _all(var, body):
    return All(var, body)


# ---- axiom formulas -------------------------------------------------------

def F_LOG0():
    return Eq(Log(ZERO), ZERO)


def F_LOG1():
    return Eq(Log(ONE), ZERO)


def F_ONE_NE():
    """Kept as a derived lemma, not an axiom. 1 ≠ 0 follows from 0+1 = 1 and 0+1 ≠ 0."""
    return Ne(ONE, ZERO)


def F_LE_REFL():
    return All(X, Le(V(X), V(X)))


def F_LE_TRANS():
    return All(
        X,
        All(
            Y,
            All(
                Z,
                Imp(And(Le(V(X), V(Y)), Le(V(Y), V(Z))), Le(V(X), V(Z))),
            ),
        ),
    )


def F_ANTISYM():
    return All(X, All(Y, Imp(And(Le(V(X), V(Y)), Le(V(Y), V(X))), Eq(V(X), V(Y)))))


def F_DOUB():
    ante = And(Ne(V(Y), ZERO), Le(V(X), Log(V(Y))))
    cons = Le(Add(V(X), ONE), Log(Add(V(Y), V(Y))))
    return All(X, All(Y, Imp(ante, cons)))


def F_NZ_DBL():
    return All(Y, Imp(Ne(V(Y), ZERO), Ne(Add(V(Y), V(Y)), ZERO)))


def F_LOG_MONO():
    return All(X, All(Y, Imp(Le(V(X), V(Y)), Le(Log(V(X)), Log(V(Y))))))


def F_LOG_LE():
    return All(X, Le(Log(V(X)), V(X)))


def F_SUCC_LE():
    return All(X, Le(V(X), Add(V(X), ONE)))


def F_SUCC_NZ():
    return All(X, Ne(Add(V(X), ONE), ZERO))


def F_ADD0_R():
    return All(X, Eq(Add(V(X), ZERO), V(X)))


def F_ADD0_L():
    return All(X, Eq(Add(ZERO, V(X)), V(X)))


def F_ADD_SUCC():
    return All(
        X,
        All(Y, Eq(Add(V(X), Add(V(Y), ONE)), Add(Add(V(X), V(Y)), ONE))),
    )


def F_MA():
    """Main Axiom ∀y (⌊log₂⌋⌊log₂⌋ y < ν(10)). Not true in ℕ."""
    return All(Y, Lt(Log(Log(V(Y))), nu(10)))


def F_FDBL():
    """Fact 3 only. ∀z (f(z) = z + z)."""
    return All(Z, Eq(F(V(Z)), Add(V(Z), V(Z))))


AXIOMS = {
    "LOG_0": F_LOG0(),
    "LOG_1": F_LOG1(),
    "LE_REFL": F_LE_REFL(),
    "LE_TRANS": F_LE_TRANS(),
    "ANTISYM": F_ANTISYM(),
    "DOUB": F_DOUB(),
    "NZ_DBL": F_NZ_DBL(),
    "LOG_MONO": F_LOG_MONO(),
    "LOG_LE": F_LOG_LE(),
    "SUCC_LE": F_SUCC_LE(),
    "SUCC_NZ": F_SUCC_NZ(),
    "ADD_ZERO_R": F_ADD0_R(),
    "ADD_ZERO_L": F_ADD0_L(),
    "ADD_SUCC": F_ADD_SUCC(),
}

MA_NAME = "MAIN"
FDBL_NAME = "F_DBL"

FEAS_AXIOMS = dict(AXIOMS)
FEAS_AXIOMS[MA_NAME] = F_MA()

FACT3_AXIOMS = dict(FEAS_AXIOMS)
FACT3_AXIOMS[FDBL_NAME] = F_FDBL()


def Ax(name, table=FEAS_AXIOMS):
    return nd_ax(name, table[name])


def A1(name, t, table=FEAS_AXIOMS):
    return nd_allE(Ax(name, table), t)


def A2(name, t, s, table=FEAS_AXIOMS):
    return nd_allE(A1(name, t, table), s)


def A3(name, t, s, u, table=FEAS_AXIOMS):
    return nd_allE(A2(name, t, s, table), u)


# ---- truth of FEAS₀ in ℕ --------------------------------------------------

def qf_true(formula, env):
    """Evaluate a quantifier-free formula under a total env name -> int."""
    k = formula[0]
    if k == "bot":
        return False
    if k == "=":
        return term_val(formula[1], env) == term_val(formula[2], env)
    if k == "<=":
        return term_val(formula[1], env) <= term_val(formula[2], env)
    if k == "and":
        return qf_true(formula[1], env) and qf_true(formula[2], env)
    if k == "imp":
        return (not qf_true(formula[1], env)) or qf_true(formula[2], env)
    raise ValueError(pp_form(formula))


def term_val(t, env):
    k = t[0]
    if k == "0":
        return 0
    if k == "1":
        return 1
    if k == "v":
        return env[t[1]]
    if k == "+":
        return term_val(t[1], env) + term_val(t[2], env)
    if k == "log":
        v = term_val(t[1], env)
        return 0 if v <= 0 else v.bit_length() - 1
    if k == "f":
        return 2 * term_val(t[1], env)
    raise ValueError(k)


def _matrix(formula):
    vs = []
    while formula[0] == "all":
        vs.append(formula[1])
        formula = formula[2]
    return vs, formula


def axiom_holds_on_box(name, formula, bound):
    """Brute-force a Π₁ sentence on {0,…,bound-1}^k. Returns the number of points."""
    vs, matrix = _matrix(formula)
    point = [0] * len(vs)
    seen = 0

    def rec(i):
        nonlocal seen
        if i == len(vs):
            env = {vs[j]: point[j] for j in range(len(vs))}
            if not qf_true(matrix, env):
                raise AssertionError(f"{name} fails at {env}")
            seen += 1
            return
        for v in range(bound):
            point[i] = v
            rec(i + 1)

    rec(0)
    return seen


def verify_feas0_numerically(bound_3=40, bound_2=120, bound_1=500):
    """Finite check. The report gives the matching induction on ℕ."""
    counts = {}
    for name, formula in AXIOMS.items():
        vs, _ = _matrix(formula)
        bound = {0: 1, 1: bound_1, 2: bound_2, 3: bound_3}[len(vs)]
        counts[name] = axiom_holds_on_box(name, formula, bound)
    return counts


def verify_main_axiom_boundary():
    """⌊log₂⌋⌊log₂⌋ y < 10  iff  y < 2^1024, for every y, including the edge."""
    assert val(nu(10)) == 10
    assert val(u_pow(10)) == 1024
    assert val(u_pow(10)) == 2**10
    assert (2**1024).bit_length() - 1 == 1024
    assert (2**1024 - 1).bit_length() - 1 == 1023
    assert (1023).bit_length() - 1 == 9
    assert (1024).bit_length() - 1 == 10
    # direct edge on the double-log
    def dlog(y):
        if y <= 0:
            return 0
        inner = y.bit_length() - 1
        return 0 if inner <= 0 else inner.bit_length() - 1

    assert dlog(0) == 0
    assert dlog(1) == 0
    assert dlog(2**1024 - 1) == 9
    assert dlog(2**1024) == 10
    assert dlog(2**1024 + 12345) == 10
    # MA instance is true below the bound and false at it
    assert dlog(2**1024 - 1) < 10
    assert not (dlog(2**1024) < 10)


# ---- shared arithmetic derivations ----------------------------------------

def prove_one_ne():
    """1 ≠ 0, from (0+1 ≠ 0) and 0+1 = 1. neqCong is neutral, not an I/E detour."""
    nnz = A1("SUCC_NZ", ZERO)  # (0+1 = 0) → ⊥
    eq = A1("ADD_ZERO_L", ONE)  # 0+1 = 1
    return nd_neqCong(eq, nnz)


def prove_zero_le_log_one():
    """0 ≤ log(1), from log(1) = 0 and ≤-reflexivity."""
    # log(1) ≤ log(1)
    refl = A1("LE_REFL", Log(ONE))
    # log(1) = 0, so replace the left-hand side
    return nd_leL(Ax("LOG_1"), refl)


def prove_loglog_one_zero():
    """log(log(1)) = 0."""
    # log(1) = 0, so log(log(1)) = log(0) = 0
    step = nd_logCong(Ax("LOG_1"))
    return nd_trans(step, Ax("LOG_0"))


def prove_zero_le_loglog_one():
    refl = A1("LE_REFL", Log(Log(ONE)))
    # log(log(1)) = 0, replace left side: 0 ≤ log(log(1))
    return nd_leL(prove_loglog_one_zero(), refl)


_add_cache = {}


def prove_add(m, n):
    """ν(m) + ν(n) = ν(m+n). Uses ADD_ZERO_R and ADD_SUCC only."""
    key = (m, n)
    if key in _add_cache:
        return _add_cache[key]
    if n == 0:
        proof = A1("ADD_ZERO_R", nu(m))
        _add_cache[key] = proof
        return proof
    ih = prove_add(m, n - 1)  # ν(m)+ν(n-1) = ν(m+n-1)
    step = A2("ADD_SUCC", nu(m), nu(n - 1))
    # step: ν(m)+(ν(n-1)+1) = (ν(m)+ν(n-1))+1
    # and ν(n) = ν(n-1)+1, ν(m+n) = ν(m+n-1)+1
    right = nd_addCong(ih, nd_refl(ONE))
    # (ν(m)+ν(n-1))+1 = ν(m+n-1)+1 = ν(m+n)
    proof = nd_trans(step, right)
    _add_cache[key] = proof
    return proof


_u_eq_cache = {}


def prove_u_eq(k):
    """u(k) = ν(2^k)."""
    if k in _u_eq_cache:
        return _u_eq_cache[k]
    if k == 0:
        # 0+1 = 1, hence u(0) = 1 = 0+1 = ν(1)
        proof = nd_sym(A1("ADD_ZERO_L", ONE))
        _u_eq_cache[k] = proof
        return proof
    prev = prove_u_eq(k - 1)  # u(k-1) = ν(2^{k-1})
    summed = nd_addCong(prev, prev)  # u(k) = ν(p)+ν(p)
    added = prove_add(2 ** (k - 1), 2 ** (k - 1))
    proof = nd_trans(summed, added)
    _u_eq_cache[k] = proof
    return proof


_u_nz_cache = {}


def prove_u_nz(k):
    """u(k) ≠ 0."""
    if k in _u_nz_cache:
        return _u_nz_cache[k]
    if k == 0:
        proof = prove_one_ne()
        _u_nz_cache[k] = proof
        return proof
    imp = A1("NZ_DBL", u_pow(k - 1))
    proof = nd_impE(imp, prove_u_nz(k - 1))
    _u_nz_cache[k] = proof
    return proof


_le_u_cache = {}


def prove_le_log_u(k):
    """ν(k) ≤ log(u(k)), i.e. k ≤ ⌊log₂(2^k)⌋."""
    if k in _le_u_cache:
        return _le_u_cache[k]
    if k == 0:
        proof = prove_zero_le_log_one()
        _le_u_cache[k] = proof
        return proof
    prev = prove_le_log_u(k - 1)
    nz = prove_u_nz(k - 1)
    conj = nd_andI(nz, prev)
    inst = A2("DOUB", nu(k - 1), u_pow(k - 1))
    proof = nd_impE(inst, conj)
    _le_u_cache[k] = proof
    return proof


def prove_ten_le_log_nu1024():
    """ν(10) ≤ log(ν(1024)), via u(10) = ν(1024) and ν(10) ≤ log(u(10))."""
    eq = prove_u_eq(10)  # u(10) = ν(1024)
    le = prove_le_log_u(10)  # ν(10) ≤ log(u(10))
    log_eq = nd_logCong(eq)  # log(u(10)) = log(ν(1024))
    return nd_leR(log_eq, le)


# ---- Fact 4 ---------------------------------------------------------------

def prove_S0():
    witness_proof = prove_zero_le_loglog_one()
    return nd_exI(Y, ONE, witness_proof, S(ZERO))


def prove_M0():
    # 1 ≠ 0 ∧ 0 ≤ log(1)
    le = prove_zero_le_log_one()
    conj = nd_andI(prove_one_ne(), le)
    return nd_exI(Y, ONE, conj, M(ZERO))


def _contradict_lt(lower, upper_lt, lo_term, hi_term):
    """From lo ≤ hi and hi < lo (i.e. hi ≤ lo ∧ hi ≠ lo) derive ⊥.

    lower proves lo ≤ hi. upper_lt proves Lt(hi, lo).
    """
    hi_le_lo = nd_andEl(upper_lt)
    hi_ne_lo = nd_andEr(upper_lt)
    both = nd_andI(lower, hi_le_lo)
    # Antisymmetry yields lo = hi; the strict half is (hi = lo) → ⊥.
    eq = nd_sym(nd_impE(A2("ANTISYM", lo_term, hi_term), both))
    return nd_impE(hi_ne_lo, eq)


def prove_neg_S10():
    """¬S(ν(10))."""
    # [S(ν(10))]^1 , matrix [ν(10) ≤ log log y]^2
    hyp_s = nd_hyp(1, S(nu(10)))
    hyp_m = nd_hyp(2, Le(nu(10), Log(Log(V(Y)))))
    ma = A1(MA_NAME, V(Y))  # log log y < ν(10)
    bot = _contradict_lt(hyp_m, ma, nu(10), Log(Log(V(Y))))
    closed = nd_exE(hyp_s, bot, Y, 2)
    return nd_impI(1, S(nu(10)), closed)


def prove_neg_M_u10():
    """¬M(u(10)), and u(10) denotes 1024."""
    hyp_m = nd_hyp(1, M(u_pow(10)))
    mat = nd_hyp(2, And(Ne(V(Y), ZERO), Le(u_pow(10), Log(V(Y)))))
    bound = nd_andEr(mat)  # 1024 ≤ log y
    le10 = prove_le_log_u(10)  # 10 ≤ log(1024)
    # log(u(10)) ≤ log(log y)
    mono = nd_impE(A2("LOG_MONO", u_pow(10), Log(V(Y))), bound)
    # 10 ≤ log log y
    lower = nd_impE(
        A3("LE_TRANS", nu(10), Log(u_pow(10)), Log(Log(V(Y)))),
        nd_andI(le10, mono),
    )
    ma = A1(MA_NAME, V(Y))
    bot = _contradict_lt(lower, ma, nu(10), Log(Log(V(Y))))
    closed = nd_exE(hyp_m, bot, Y, 2)
    return nd_impI(1, M(u_pow(10)), closed)


def prove_neg_M_nu1024():
    """¬M(ν(1024)). Same arithmetic, with ν(1024) in place of u(10)."""
    hyp_m = nd_hyp(1, M(nu(1024)))
    mat = nd_hyp(2, And(Ne(V(Y), ZERO), Le(nu(1024), Log(V(Y)))))
    bound = nd_andEr(mat)
    le10 = prove_ten_le_log_nu1024()
    mono = nd_impE(A2("LOG_MONO", nu(1024), Log(V(Y))), bound)
    lower = nd_impE(
        A3("LE_TRANS", nu(10), Log(nu(1024)), Log(Log(V(Y)))),
        nd_andI(le10, mono),
    )
    ma = A1(MA_NAME, V(Y))
    bot = _contradict_lt(lower, ma, nu(10), Log(Log(V(Y))))
    closed = nd_exE(hyp_m, bot, Y, 2)
    return nd_impI(1, M(nu(1024)), closed)


def prove_M_successor():
    """∀x (M(x) → M(x+1))."""
    mat = nd_hyp(2, And(Ne(V(Y), ZERO), Le(V(X), Log(V(Y)))))
    inst = A2("DOUB", V(X), V(Y))
    le = nd_impE(inst, mat)  # x+1 ≤ log(y+y)
    ynz = nd_andEl(mat)
    sum_nz = nd_impE(A1("NZ_DBL", V(Y)), ynz)
    conj = nd_andI(sum_nz, le)
    witness = Add(V(Y), V(Y))
    ex = nd_exI(Y, witness, conj, M(Add(V(X), ONE)))
    major = nd_hyp(1, M(V(X)))
    after = nd_exE(major, ex, Y, 2)
    imp = nd_impI(1, M(V(X)), after)
    return nd_allI(X, imp)


def prove_down_S():
    """∀a∀b (a ≤ b → (S(b) → S(a)))."""
    hab = nd_hyp(1, Le(V(A), V(B)))
    hb = nd_hyp(3, Le(V(B), Log(Log(V(Y)))))
    trans = nd_impE(
        A3("LE_TRANS", V(A), V(B), Log(Log(V(Y)))),
        nd_andI(hab, hb),
    )
    ex = nd_exI(Y, V(Y), trans, S(V(A)))
    after = nd_exE(nd_hyp(2, S(V(B))), ex, Y, 3)
    imp_s = nd_impI(2, S(V(B)), after)
    imp = nd_impI(1, Le(V(A), V(B)), imp_s)
    return nd_allI(A, nd_allI(B, imp))


def prove_down_M():
    """∀a∀b (a ≤ b → (M(b) → M(a)))."""
    hab = nd_hyp(1, Le(V(A), V(B)))
    mat = nd_hyp(3, And(Ne(V(Y), ZERO), Le(V(B), Log(V(Y)))))
    trans = nd_impE(
        A3("LE_TRANS", V(A), V(B), Log(V(Y))),
        nd_andI(hab, nd_andEr(mat)),
    )
    conj = nd_andI(nd_andEl(mat), trans)
    ex = nd_exI(Y, V(Y), conj, M(V(A)))
    after = nd_exE(nd_hyp(2, M(V(B))), ex, Y, 3)
    imp_m = nd_impI(2, M(V(B)), after)
    imp = nd_impI(1, Le(V(A), V(B)), imp_m)
    return nd_allI(A, nd_allI(B, imp))


def _loglog_le_log_succ(y_term):
    """log(log(y)) ≤ log(y+1), for an arbitrary term y (may be open)."""
    log_le = A1("LOG_LE", y_term)  # log y ≤ y
    mono1 = nd_impE(A2("LOG_MONO", Log(y_term), y_term), log_le)
    succ = A1("SUCC_LE", y_term)  # y ≤ y+1
    mono2 = nd_impE(A2("LOG_MONO", y_term, Add(y_term, ONE)), succ)
    return nd_impE(
        A3("LE_TRANS", Log(Log(y_term)), Log(y_term), Log(Add(y_term, ONE))),
        nd_andI(mono1, mono2),
    )


def prove_S_imp_M():
    """∀x (S(x) → M(x)). Witness y+1, which is never zero."""
    hx = nd_hyp(2, Le(V(X), Log(Log(V(Y)))))
    bridge = _loglog_le_log_succ(V(Y))
    lower = nd_impE(
        A3("LE_TRANS", V(X), Log(Log(V(Y))), Log(Add(V(Y), ONE))),
        nd_andI(hx, bridge),
    )
    nnz = A1("SUCC_NZ", V(Y))
    conj = nd_andI(nnz, lower)
    ex = nd_exI(Y, Add(V(Y), ONE), conj, M(V(X)))
    after = nd_exE(nd_hyp(1, S(V(X))), ex, Y, 2)
    imp = nd_impI(1, S(V(X)), after)
    return nd_allI(X, imp)


def _G():
    return Ex(X, And(S(V(X)), Neg(S(Add(V(X), ONE)))))


def prove_threshold():
    """∃x (S(x) ∧ ¬S(x+1)), by the classical chain S(0),…,S(9), ¬S(10).

    Each step concludes S(ν(n+1)) by ⊥c on an existential formula. That
    conclusion is never the major premise of an elimination, so the
    derivation is normal in Sazonov's sense (no maximal segment).
    """
    H = 7
    g = _G()
    neg_g = Neg(g)
    s = prove_S0()  # closed S(0); H is not open here
    for n in range(0, 9):
        label = 1000 + n
        neg_next = nd_hyp(label, Neg(S(nu(n + 1))))
        conj = nd_andI(s, neg_next)
        ex = nd_exI(X, nu(n), conj, g)
        bot = nd_impE(nd_hyp(H, neg_g), ex)
        s = nd_botC(label, S(nu(n + 1)), bot)
    # s : S(ν(9)) under H
    conj = nd_andI(s, prove_neg_S10())
    ex = nd_exI(X, nu(9), conj, g)
    bot = nd_impE(nd_hyp(H, neg_g), ex)
    return nd_botC(H, g, bot)


def prove_fact5():
    """¬∀x (M(x) → M(x+1)).

    The implications M(ν(k)) → M(ν(k+1)) are instances of the *assumption*,
    not conclusions of →I, so each →E is normal. The refutation of M(ν(1024))
    is inlined; it is not proved, closed, and then eliminated.
    """
    H = 1
    succ = All(X, Imp(M(V(X)), M(Add(V(X), ONE))))
    cur = prove_M0()  # M(0) = M(ν(0))
    for k in range(1024):
        imp = nd_allE(nd_hyp(H, succ), nu(k))
        cur = nd_impE(imp, cur)
    # cur : M(ν(1024)) under H. Open the witness and refute it.
    mat = nd_hyp(2, And(Ne(V(Y), ZERO), Le(nu(1024), Log(V(Y)))))
    bound = nd_andEr(mat)
    le10 = prove_ten_le_log_nu1024()
    mono = nd_impE(A2("LOG_MONO", nu(1024), Log(V(Y))), bound)
    lower = nd_impE(
        A3("LE_TRANS", nu(10), Log(nu(1024)), Log(Log(V(Y)))),
        nd_andI(le10, mono),
    )
    ma = A1(MA_NAME, V(Y))
    bot = _contradict_lt(lower, ma, nu(10), Log(Log(V(Y))))
    bot = nd_exE(cur, bot, Y, 2)
    return nd_impI(H, succ, bot)


# ---- Fact 3 ---------------------------------------------------------------

_f_nz_cache = {}


def prove_f_nz(k):
    """f^k(1) ≠ 0. Congruence rewrites the doubled sum; it is not an I/E detour."""
    if k in _f_nz_cache:
        return _f_nz_cache[k]
    if k == 0:
        proof = prove_one_ne()
        _f_nz_cache[k] = proof
        return proof
    prev = fpow(k - 1)
    eq = A1(FDBL_NAME, prev, FACT3_AXIOMS)  # f(prev) = prev+prev
    sum_nz = nd_impE(A1("NZ_DBL", prev), prove_f_nz(k - 1))
    # sum_nz : (prev+prev) ≠ 0, i.e. (prev+prev = 0) → ⊥
    # eq has f(prev) on the left and prev+prev on the right. neqCong replaces
    # the left term of the negated equation. Flip eq first.
    proof = nd_neqCong(nd_sym(eq), sum_nz)
    _f_nz_cache[k] = proof
    return proof


_le_f_cache = {}


def prove_le_log_f(k):
    """ν(k) ≤ log(f^k(1))."""
    if k in _le_f_cache:
        return _le_f_cache[k]
    if k == 0:
        proof = prove_zero_le_log_one()
        _le_f_cache[k] = proof
        return proof
    prev_term = fpow(k - 1)
    prev = prove_le_log_f(k - 1)
    nz = prove_f_nz(k - 1)
    conj = nd_andI(nz, prev)
    inst = A2("DOUB", nu(k - 1), prev_term)
    raw = nd_impE(inst, conj)  # ν(k) ≤ log(prev+prev)
    eq = A1(FDBL_NAME, prev_term, FACT3_AXIOMS)  # f(prev) = prev+prev
    log_eq = nd_logCong(nd_sym(eq))  # log(prev+prev) = log(f(prev))
    proof = nd_leR(log_eq, raw)
    _le_f_cache[k] = proof
    return proof


def prove_fact3():
    """⊥ from FEAS + ∀x(f(x) = x+x).

    The spine instantiates DOUB and rewrites log(t+t) to log(f(t)) by the
    neutral congruence rules. No implication is introduced and then eliminated,
    and the universal axioms are never the conclusion of ∀I.
    """
    upper_term = fpow(1024)
    # ν(1024) ≤ log(f^1024(1))
    big = prove_le_log_f(1024)
    # ν(10) ≤ log(ν(1024))
    le10 = prove_ten_le_log_nu1024()
    mono = nd_impE(A2("LOG_MONO", nu(1024), Log(upper_term)), big)
    lower = nd_impE(
        A3("LE_TRANS", nu(10), Log(nu(1024)), Log(Log(upper_term))),
        nd_andI(le10, mono),
    )
    ma = A1(MA_NAME, upper_term)
    return _contradict_lt(lower, ma, nu(10), Log(Log(upper_term)))


def prove_feas_bot(c: int):
    """⊥ from FEAS₀ plus ∀y (⌊log₂⌋⌊log₂⌋ y < ν(c)).

    The Main Axiom instance is taken at u(2^c), whose value is 2^{2^c}.
    For c = 10 this is Sazonov's axiom and the term u(1024). The term DAG
    has 2^c nodes; it is not a 2^{2^c}-leaf Python tree.
    """
    if c < 0:
        raise ValueError(c)
    height = 1 << c  # 2^c, so u(height) has value 2^{2^c}
    ma = All(Y, Lt(Log(Log(V(Y))), nu(c)))
    table = dict(FEAS_AXIOMS)
    table[MA_NAME] = ma
    big = prove_le_log_u(height)  # ν(2^c) ≤ log(u(2^c))
    # ν(c) ≤ log(ν(2^c)), via u(c) = ν(2^c).
    le_c = prove_le_log_u(c)  # ν(c) ≤ log(u(c))
    eq = prove_u_eq(c)  # u(c) = ν(2^c)
    le_nu = nd_leR(nd_logCong(eq), le_c)
    upper = u_pow(height)
    mono = nd_impE(A2("LOG_MONO", nu(height), Log(upper)), big)
    lower = nd_impE(
        A3("LE_TRANS", nu(c), Log(nu(height)), Log(Log(upper))),
        nd_andI(le_nu, mono),
    )
    ma_at = nd_allE(nd_ax(MA_NAME, ma), upper)
    return _contradict_lt(lower, ma_at, nu(c), Log(Log(upper)))


def prove_M_witness(n: int):
    """M(ν(n)) from FEAS₀ alone, for n ≥ 0. Witness u(n), value 2^n.

    n = 0 is the closed proof M(0) already in Fact 4. For n ≥ 1 the atom is
    ν(n) ≤ log(u(n)), whose largest term is log(u(n)).
    """
    if n == 0:
        return prove_M0()
    le = prove_le_log_u(n)  # ν(n) ≤ log(u(n))
    nz = prove_u_nz(n)
    conj = nd_andI(nz, le)
    return nd_exI(Y, u_pow(n), conj, M(nu(n)))


def fact4_targets():
    """The nine statements, in the order of Sazonov's Fact 4."""
    ten24 = u_pow(10)
    return [
        ("S(0)", prove_S0, S(ZERO)),
        ("¬S(10)", prove_neg_S10, Neg(S(nu(10)))),
        ("∃x(S(x)∧¬S(x+1))", prove_threshold, _G()),
        ("M(0)", prove_M0, M(ZERO)),
        ("¬M(1024)", prove_neg_M_u10, Neg(M(ten24))),
        ("∀x(M(x)→M(x+1))", prove_M_successor, All(X, Imp(M(V(X)), M(Add(V(X), ONE))))),
        (
            "∀x≤y(S(y)→S(x))",
            prove_down_S,
            All(A, All(B, Imp(Le(V(A), V(B)), Imp(S(V(B)), S(V(A)))))),
        ),
        (
            "∀x≤y(M(y)→M(x))",
            prove_down_M,
            All(A, All(B, Imp(Le(V(A), V(B)), Imp(M(V(B)), M(V(A)))))),
        ),
        ("∀x(S(x)→M(x))", prove_S_imp_M, All(X, Imp(S(V(X)), M(V(X))))),
    ]


def deliberate_detour():
    """→I immediately followed by →E. The checker must reject this."""
    atom = Eq(ZERO, ZERO)
    body = nd_hyp(1, atom)
    imp = nd_impI(1, atom, body)  # (0=0) → (0=0), vacuous? body uses the hyp.
    # Actually body is hyp 1, so impI discharges it: 0=0 → 0=0.
    # Then →E with refl. Major is impI. Maximal formula.
    return nd_impE(imp, nd_refl(ZERO))
