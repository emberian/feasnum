import importlib.util
import sys
from pathlib import Path

P = Path(__file__).resolve().parent.parent / 'artifact' / 'feas.py'
spec = importlib.util.spec_from_file_location('feas', P)
feas = importlib.util.module_from_spec(spec)
sys.modules['feas'] = feas
spec.loader.exec_module(feas)

F, S, Add, Exp = feas.F, feas.S, feas.Add, feas.Exp
ZERO = feas.ZERO
Var, Eq, Imp, All = feas.Var, feas.Eq, feas.Imp, feas.All
assume, impI, impE, allI, allE = feas.assume, feas.impI, feas.impE, feas.allI, feas.allE
mp, inst = feas.mp, feas.inst


def valid(T, root):
    assert not root.hyps, root.hyps
    assert root.concl is feas.BOT
    return root


def numeral_lemma(T, n, force=False):
    # Repeatedly use L(x) = F(x) -> F(SSx).
    if n == 0:
        return mp(T.axiom('NotTheta'), T.axiom('Zero0'))
    if n < 8 and not force:
        return feas.refute_direct(T, n)
    x = Var('x')
    hx = assume(F(x))
    p1 = mp(inst(T.axiom('Step0'), x), hx)
    p2 = mp(inst(T.axiom('Step0'), S(x)), p1)
    L = allI(impI(p2, F(x)), 'x')
    th = T.axiom('Zero0')
    t = ZERO
    for _ in range(n // 2):
        th = mp(inst(L, t), th)
        t = S(S(t))
    if n % 2:
        th = mp(inst(T.axiom('Step0'), t), th)
    return mp(T.axiom('NotTheta'), th)


def onecut_opt(T, n):
    zero = T.axiom('Zero0')
    step = T.axiom('Step0')
    cong = T.axiom('Cong0')
    u, y = Var('u'), Var('y')
    def I(t):
        return All('y', Imp(F(y), F(Add(y, Exp(t)))))
    hy = assume(F(y))
    st = mp(inst(step, y), hy)
    z1 = mp(inst(cong, S(y), Add(y, Exp(ZERO))),
            inst(T.axiom('SuccExp0'), y), st)
    th = allI(impI(z1, F(y)), 'y')

    if n == 1:
        # Directly derive I(1) from the closed theorem I(0).
        p1 = mp(inst(th, y), hy)
        p2 = mp(inst(th, Add(y, Exp(ZERO))), p1)
        p3 = mp(inst(cong, Add(Add(y, Exp(ZERO)), Exp(ZERO)), Add(y, Exp(S(ZERO)))),
                inst(T.axiom('ExpStep'), y, ZERO), p2)
        th = allI(impI(p3, F(y)), 'y')
    elif n >= 2:
        hI = assume(I(u))
        p1 = mp(inst(hI, y), hy)
        p2 = mp(inst(hI, Add(y, Exp(u))), p1)
        p3 = mp(inst(cong, Add(Add(y, Exp(u)), Exp(u)), Add(y, Exp(S(u)))),
                inst(T.axiom('ExpStep'), y, u), p2)
        step1 = allI(impI(allI(impI(p3, F(y)), 'y'), I(u)), 'u')
        t = ZERO
        for _ in range(n):
            th = mp(inst(step1, t), th)
            t = S(t)

    # Directly descend from the closed theorem I(n).
    tn = feas.numeral(n)
    d1 = mp(inst(th, ZERO), zero)
    d2 = mp(inst(cong, Add(ZERO, Exp(tn)), Exp(tn)),
            inst(T.axiom('ZeroAdd'), Exp(tn)), d1)
    return mp(T.axiom('NotTheta'), d2)


def onecut(T, n, share=True):
    zero = T.axiom('Zero0')
    step = T.axiom('Step0')
    cong = T.axiom('Cong0')
    u, y = Var('u'), Var('y')
    def I(t):
        return All('y', Imp(F(y), F(Add(y, Exp(t)))))
    hI = assume(I(u))
    hy = assume(F(y))
    def fresh_hyp(a, old):
        return old if share else assume(a)

    # Zero1: I(0)
    hy0 = fresh_hyp(F(y), hy)
    st = mp(inst(step, y), hy0)
    z1 = mp(inst(cong, S(y), Add(y, Exp(ZERO))),
            inst(T.axiom('SuccExp0'), y), st)
    zero1 = allI(impI(z1, F(y)), 'y')

    # Step1: forall u, I(u) -> I(Su)
    hI1 = fresh_hyp(I(u), hI)
    hy1 = fresh_hyp(F(y), hy)
    p1 = mp(inst(hI1, y), hy1)
    p2 = mp(inst(hI1, Add(y, Exp(u))), p1)
    p3 = mp(inst(cong, Add(Add(y, Exp(u)), Exp(u)), Add(y, Exp(S(u)))),
            inst(T.axiom('ExpStep'), y, u), p2)
    step1 = allI(impI(allI(impI(p3, F(y)), 'y'), I(u)), 'u')

    # Down0: forall u, I(u) -> F(2^u)
    hI2 = fresh_hyp(I(u), hI)
    d1 = mp(inst(hI2, ZERO), zero)
    d2 = mp(inst(cong, Add(ZERO, Exp(u)), Exp(u)),
            inst(T.axiom('ZeroAdd'), Exp(u)), d1)
    down = allI(impI(d2, I(u)), 'u')

    th, t = zero1, ZERO
    for _ in range(n):
        th = mp(inst(step1, t), th)
        t = S(t)
    th = mp(inst(down, t), th)
    return mp(T.axiom('NotTheta'), th)


def show(name, root):
    st = feas.measure(root)
    print(name, st)
    return st


if __name__ == '__main__':
    print('NUMERALS')
    for n in range(13):
        T = feas.T1(feas.theta(0, n))
        r = numeral_lemma(T, n)
        show('n=%d' % n, valid(T, r))
    print('EXP')
    for n in range(7):
        T = feas.T1(feas.theta(1, n))
        for name, r in [('unfolded', feas.refute_unfolded(T, n)),
                        ('oldcuts', feas.refute_cuts(T, 1, n)),
                        ('onecut', onecut(T, n)),
                        ('onecut-noshare', onecut(T, n, False)),
                        ('onecut-opt', onecut_opt(T, n))]:
            show('n=%d %s' % (n, name), valid(T, r))
