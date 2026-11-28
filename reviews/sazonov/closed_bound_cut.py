"""One cut with a closed bound lowers the cut-free term threshold.

For the Main Axiom with cutoff c, `forall y (log log y < nu(c))`, a cut-free
refutation needs a term of 2^h leaves, h = 2^c (review section 4; the Lean
theorem `feas_metatheorem` at c = 10). This script builds a refutation with a
single existential detour

    exists w (w <= u(h - d)  and  w != 0  and  nu(h - d) <= log w)

whose bound u(h - d) is a closed term of the original language, written out in
full, with 2^(h - d) leaves. The eigenvariable w is then doubled d times in a
term D_d(w) with 2^d leaves, all of them the variable w, and the Main Axiom is
instantiated at D_d(w).

- d = 1: the largest term is the bound, 2^(h - 1) leaves: half the threshold.
  At c = 2 this is the control of reviews/devin-wave2-audit.md (83 nodes,
  sizes 8 / 16 / 32).
- d = h / 2: the bound and D_d(w) both have 2^(h / 2) leaves: the square root
  of the threshold.

Substituting the witness for the eigenvariable turns D_d(w) into u(h), with
2^h leaves. The script measures both the written maximum and the maximum after
that substitution; the second equals the cut-free threshold in every run.

Run: python3 -B reviews/sazonov/closed_bound_cut.py [c d ...]
Default pairs: (2,1) (3,1) (4,1) (3,4) (4,8) (5,16). The pinned cutoff c = 10
is not run: `feaslib.subst_term` walks terms as trees, and the smallest term
maximum this family reaches there is 2^512 leaves. At c = 1 and at (2,2) the
auxiliary numeral sums are larger than the bound, so the family starts above.
"""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.setrecursionlimit(30000)
sys.path.insert(0, str(Path(__file__).resolve().parent))
import feaslib as f
import proofs as p

W = "w"
LABEL = 900
DEFAULT = [(2, 1), (3, 1), (4, 1), (3, 4), (4, 8), (5, 16)]


def build(c, d):
    height = 1 << c
    k = height - d
    assert 1 <= d <= height
    table = dict(p.AXIOMS)
    main = f.All(p.Y, f.Lt(f.Log(f.Log(f.V(p.Y))), f.nu(c)))
    table[p.MA_NAME] = main

    bound = f.u_pow(k)
    w = f.V(W)

    def matrix(v):
        return f.And(f.Le(v, bound), f.And(f.Ne(v, f.ZERO), f.Le(f.nu(k), f.Log(v))))

    payload = f.nd_andI(p.A1("LE_REFL", bound), f.nd_andI(p.prove_u_nz(k), p.prove_le_log_u(k)))
    cut_formula = f.Ex(W, matrix(w))
    major = f.nd_exI(W, bound, payload, cut_formula)

    # nonzero: top != 0, larger: nu(i) <= log top, for top = D_j(w), i = k + j.
    # The pair is rebuilt by andI only as a minor premise, so it is no detour.
    opened = f.nd_andEr(f.nd_hyp(LABEL, matrix(w)))
    nonzero, larger = f.nd_andEl(opened), f.nd_andEr(opened)
    top = w
    for i in range(k, height):
        pair = opened if i == k else f.nd_andI(nonzero, larger)
        nonzero, larger = (
            f.nd_impE(p.A1("NZ_DBL", top), nonzero),
            f.nd_impE(p.A2("DOUB", f.nu(i), top), pair),
        )
        top = f.Add(top, top)
    mono = f.nd_impE(p.A2("LOG_MONO", f.nu(height), f.Log(top)), larger)
    le_nu = f.nd_leR(f.nd_logCong(p.prove_u_eq(c)), p.prove_le_log_u(c))
    lower = f.nd_impE(
        p.A3("LE_TRANS", f.nu(c), f.Log(f.nu(height)), f.Log(f.Log(top))),
        f.nd_andI(le_nu, mono),
    )
    main_at = f.nd_allE(f.nd_ax(p.MA_NAME, main), top)
    bottom = p._contradict_lt(lower, main_at, f.nu(c), f.Log(f.Log(top)))
    return f.nd_exE(major, bottom, W, LABEL), table, cut_formula, bound


def audit(c, d):
    result, table, cut_formula, bound = build(c, d)
    goal, opens, _ = f.check_nd(result)
    assert goal == f.Bot() and not opens, "not a closed refutation"

    nodes = f.dag_nodes(result)
    cuts = []
    for node in nodes:
        rule = node[0]
        if rule == "ax":
            assert table[node[1]] == node[2], f"axiom {node[1]} is not the pinned sentence"
        if rule in f._MAJOR:
            major = f._MAJOR[rule](node)
            kind, origin = f.segment_origin(major)
            if kind == "perm" or (kind == "intro" and origin == f._ELIM_INTRO[rule]):
                cuts.append(f.check_nd(major)[0])
    # Exactly one detour, on the bounded existential.
    assert cuts == [cut_formula], [x[0] for x in cuts]
    assert not f.free_term(bound), "the cut bound has a free variable"
    assert W not in f.free_form(cut_formula)

    terms = f.derivation_terms(result)
    written = f.max_sizes(result)
    expanded = max(f.lam(f.subst_term(t, W, bound)) for t in terms)

    height = 1 << c
    threshold = 1 << height
    cut_free = f.max_sizes(p.prove_feas_bot(c))["lambda"]
    assert cut_free == threshold, (cut_free, threshold)
    assert written["lambda"] == max(1 << (height - d), 1 << d) == max(f.lam(bound), 1 << d), written
    assert written["lambda"] < threshold
    assert expanded == threshold, (expanded, threshold)
    print(
        f"cutoff {c}, {d} doubling(s) of the eigenvariable: closed bottom, {len(nodes)} DAG nodes, "
        f"1 detour (ex), bound u({height - d}) closed with {f.lam(bound)} leaves, "
        f"written sizes {written}, cut-free threshold {threshold} leaves, "
        f"largest leaf count after substituting the witness {expanded}"
    )
    return len(nodes), written


if __name__ == "__main__":
    nums = [int(a) for a in sys.argv[1:]]
    pairs = list(zip(nums[0::2], nums[1::2])) or DEFAULT
    for c, d in pairs:
        nodes, written = audit(c, d)
        if (c, d) == (2, 1):
            assert nodes == 83 and written == {"lambda": 8, "alpha": 16, "pi": 32}, (nodes, written)
