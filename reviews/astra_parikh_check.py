from pathlib import Path
"""Closed ND proofs using only the supplied artifact kernel. Run with python3 -B."""
import sys
import subprocess
import types
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "artifact"))
import feas as f


def doubling(h):
    T = f.T1(f.theta(1, h))
    y = f.Var("y")
    def body(j, t):
        return f.Imp(f.F(t), f.F(f.Add(t, f.Exp(f.numeral(j)))))
    def transport(s, t, equality, premise):
        return f.mp(f.inst(T.axiom("Cong0"), s, t), equality, premise)

    hy = f.assume(f.F(y))
    start = f.mp(f.inst(T.axiom("Step0"), y), hy)
    end = f.Add(y, f.Exp(f.ZERO))
    first = transport(f.S(y), end, f.inst(T.axiom("SuccExp0"), y), start)
    proof = f.allI(f.impI(first, hy.concl), "y")
    for j in range(h):
        old = f.All("y", body(j, y))
        lemma = f.assume(old)
        mid = f.Add(y, f.Exp(f.numeral(j)))
        twice = f.mp(f.inst(lemma, mid), f.mp(f.inst(lemma, y), hy))
        end = f.Add(y, f.Exp(f.numeral(j+1)))
        move = f.inst(T.axiom("ExpStep"), y, f.numeral(j))
        next_proof = transport(twice.concl.args[0], end, move, twice)
        block = f.allI(f.impI(next_proof, hy.concl), "y")
        proof = f.mp(f.impI(block, old), proof)

    at_zero = f.mp(f.inst(proof, f.ZERO), T.axiom("Zero0"))
    target = f.theta(1, h)
    finish = transport(at_zero.concl.args[0], target,
                       f.inst(T.axiom("ZeroAdd"), target), at_zero)
    return f.mp(T.axiom("NotTheta"), finish)



def padded_three():
    T = f.T1(f.numeral(3))
    proof = f.refute_direct(T, 3)
    atom = f.F(f.ZERO)
    universal = f.allI(f.impI(f.assume(atom), atom), "unused")
    identity = f.allE(universal, f.ZERO)
    return f.mp(f.impI(proof, identity.concl), identity)


if __name__ == "__main__":
    current = f
    old = types.ModuleType("feas_as_read")
    source = subprocess.check_output(["git", "-C", str(Path(__file__).resolve().parent.parent),
                                      "show", "e321422:artifact/feas.py"])
    exec(compile(source, "e321422:artifact/feas.py", "exec"), old.__dict__)
    for name, module in [("as first read", old), ("working copy", current)]:
        f = module
        print(name)
        for h in (0, 1, 2, 3, 4, 5, 7, 8, 9):
            p = doubling(h)
            assert p.concl is f.BOT and not p.hyps
            st = f.measure(p)
            assert (st["n"], st["k"], st.get("r_raw", st["r"])) == (1, 2*h+1, 0)
            f.row("doubling", f"2^{h}", (1, h), p)
        f.row("padding", "3", (0, 3), padded_three())
