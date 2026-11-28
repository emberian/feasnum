"""Refute the syntactic bounded-cut claim in reviews/grok-sazonov-1995 §7.

Run with Python 3.14+ (cached tuple hashes) and the read-only checkout.
Only bounded existential formulas are introduced and then eliminated.
"""
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
sys.setrecursionlimit(30000)
repo = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(repo / "reviews" / "sazonov"))
import feaslib as f
import proofs as p


def evidence(term, i):
    return f.And(f.Ne(term, f.ZERO), f.Le(f.nu(i), f.Log(term)))


def build():
    saved = []
    value = f.ONE
    facts = f.nd_andI(p.prove_one_ne(), p.prove_zero_le_log_one())
    for i in range(1024):
        cap = f.Add(value, value)
        nz = f.nd_impE(p.A1("NZ_DBL", value), f.nd_andEl(facts))
        bound = f.nd_impE(p.A2("DOUB", f.nu(i), value), facts)
        payload = f.nd_andI(p.A1("LE_REFL", cap), f.nd_andI(nz, bound))
        name = f"w{i+1}"
        value = f.V(name)
        matrix = f.And(f.Le(value, cap), evidence(value, i + 1))
        major = f.nd_exI(name, cap, payload, f.Ex(name, matrix))
        label = i + 100
        saved.append((major, name, label))
        facts = f.nd_andEr(f.nd_hyp(label, matrix))

    log_lower = f.nd_impE(p.A2("LOG_MONO", f.nu(1024), f.Log(value)), f.nd_andEr(facts))
    join = p.A3("LE_TRANS", f.nu(10), f.Log(f.nu(1024)), f.Log(f.Log(value)))
    lower = f.nd_impE(join, f.nd_andI(p.prove_ten_le_log_nu1024(), log_lower))
    result = p._contradict_lt(lower, p.A1("MAIN", value), f.nu(10), f.Log(f.Log(value)))
    for major, name, label in reversed(saved):
        result = f.nd_exE(major, result, name, label)
    return result


def bounded(form):
    # Recognize only the fragment used here. The bound may contain earlier
    # eigenvariables. Its syntax cannot refer to the variable it bounds.
    tag = form[0]
    if tag == "ex":
        _, v, matrix = form
        return (matrix[0] == "and" and matrix[1][:2] == ("<=", f.V(v))
                and v not in f.free_term(matrix[1][2]) and bounded(matrix[2]))
    if tag == "all":
        return False
    if tag in ("and", "imp"):
        return bounded(form[1]) and bounded(form[2])
    return tag in ("=", "<=", "bot")


def audit(result):
    goal, opens, _ = f.check_nd(result)
    assert goal == f.Bot() and not opens
    cuts = Counter()
    nodes = f.dag_nodes(result)
    for node in nodes:
        rule = node[0]
        if rule == "ax":
            assert p.FEAS_AXIOMS[node[1]] == node[2]
        if rule in f._MAJOR:
            major = f._MAJOR[rule](node)
            kind, origin = f.segment_origin(major)
            if kind == "perm" or (kind == "intro" and origin == f._ELIM_INTRO[rule]):
                formula = f.check_nd(major)[0]
                assert bounded(formula), (rule, formula[0])
                cuts[formula[0]] += 1
    sizes = f.max_sizes(result)
    assert cuts["ex"] == 1024 and sizes["lambda"] < (1 << 1024)
    print("closed bottom,", len(nodes), "DAG nodes, bounded detours", dict(cuts), "sizes", sizes)


if __name__ == "__main__":
    audit(build())
