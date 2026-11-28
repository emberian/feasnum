import kimi_explore as e

f = e.feas
F, S, ZERO = f.F, f.S, f.ZERO
Var, Fn, Eq, Imp, All = f.Var, f.Fn, f.Eq, f.Imp, f.All
assume, impI, allI = f.assume, f.impI, f.allI
mp, inst = e.mp, e.inst


def closed(th, concl=None):
    assert not th.hyps
    if concl is not None:
        assert th.concl is concl, (th.concl, concl)
    return th


def refute(th, target, T):
    closed(th, target)
    root = mp(T.axiom('NotTarget'), th)
    assert not root.hyps and root.concl is f.BOT
    return root


def transitivity():
    t, s, u = ZERO, Fn('c'), Fn('d')
    a, b, c = Var('a'), Var('b'), Var('c')
    trans = All('a', All('b', All('c',
        Imp(Eq(a, b), Imp(Eq(b, c), Eq(a, c))))))
    T = f.Theory({'E_ts': Eq(t, s), 'E_su': Eq(s, u), 'Trans': trans,
                  'NotTarget': Imp(Eq(t, u), f.BOT)})
    p = mp(inst(T.axiom('Trans'), t, s, u), T.axiom('E_ts'), T.axiom('E_su'))
    root = refute(p, Eq(t, u), T)
    return T, p, root


def detachment(s=3):
    assert s >= 3
    A = F(ZERO)
    B = F(f.numeral(s - 2))
    assert A.size == 2 and B.size == s
    T = f.Theory({'A': A, 'AB': Imp(A, B), 'NotTarget': Imp(B, f.BOT)})
    p = mp(T.axiom('AB'), T.axiom('A'))
    root = refute(p, B, T)

    hA = assume(A)
    hAB = assume(Imp(A, B))
    combined = impI(impI(mp(hAB, hA), Imp(A, B)), A)
    closed(combined, Imp(A, Imp(Imp(A, B), B)))
    return T, A, B, p, root, combined


def mem(x, s):
    return Eq(Fn('mem', x, s), ZERO)


def extensionality():
    empty = Fn('empty')
    union = Fn('union', empty, empty)
    x, s, u = Var('x'), Var('s'), Var('u')
    E1 = All('x', Imp(mem(x, empty), mem(x, union)))
    E2 = All('x', Imp(mem(x, union), mem(x, empty)))
    ext = All('s', All('u',
        Imp(All('x', Imp(mem(x, s), mem(x, u))),
            Imp(All('x', Imp(mem(x, u), mem(x, s))), Eq(s, u)))))
    T = f.Theory({'Ext_empty_union': E1, 'Ext_union_empty': E2, 'Ext': ext,
                  'NotTarget': Imp(Eq(empty, union), f.BOT)})
    p = mp(inst(T.axiom('Ext'), empty, union),
           T.axiom('Ext_empty_union'), T.axiom('Ext_union_empty'))
    root = refute(p, Eq(empty, union), T)
    return T, empty, union, E1, E2, p, root


def brief(name, th):
    print(name, f.measure(th))


if __name__ == '__main__':
    T, p, root = transitivity()
    brief('transitivity equality', p)
    brief('transitivity BOT', root)
    print('transitivity input measures', f.measure(T.axiom('E_ts')), f.measure(T.axiom('E_su')))

    for s in range(3, 9):
        T, A, B, p, root, combined = detachment(s)
        print('detachment s', s, 'sizes', A.size, Imp(A, B).size, B.size)
        brief('detachment B', p)
        brief('detachment BOT', root)
        brief('combined', combined)

    T, empty, union, E1, E2, p, root = extensionality()
    print('HF terms empty union(empty,empty)')
    brief('extensionality E1', T.axiom('Ext_empty_union'))
    brief('extensionality E2', T.axiom('Ext_union_empty'))
    brief('extensionality equality', p)
    brief('extensionality BOT', root)
