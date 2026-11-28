"""Run the FEAS checker. Writes results.json next to this file."""

import json
import sys
from pathlib import Path

sys.setrecursionlimit(100_000)

from feaslib import serial, summarise, normal_failures, check_nd, pp_form, NDError, Bot, max_sizes, dag_nodes, tree_nodes
from proofs import (
    AXIOMS,
    FACT3_AXIOMS,
    FEAS_AXIOMS,
    deliberate_detour,
    fact4_targets,
    prove_M0,
    prove_S0,
    prove_add,
    prove_fact3,
    prove_fact5,
    prove_le_log_u,
    prove_threshold,
    prove_u_eq,
    verify_feas0_numerically,
    verify_main_axiom_boundary,
    val,
    nu,
    u_pow,
)

HERE = Path(__file__).resolve().parent


def _count_doub(node, seen=None):
    """Distinct DOUB instantiations: outer ∀E of ∀E of the DOUB axiom."""
    if seen is None:
        seen = set()
    if node in seen:
        return 0
    seen.add(node)
    from feaslib import _children
    total = 0
    if (
        node[0] == "allE"
        and node[1][0] == "allE"
        and node[1][1][0] == "ax"
        and node[1][1][1] == "DOUB"
    ):
        total = 1
    for child in _children(node):
        total += _count_doub(child, seen)
    return total


def show(row):
    print(
        f"{row['name']}: dag={row['dag_lines']} tree={row['tree_nodes']} "
        f"λ={row['lambda']} α={row['alpha']} π={row['pi']} axioms={len(row['axioms'])}"
    )


def main():
    print("boundary…")
    verify_main_axiom_boundary()
    print("FEAS₀ on a box…")
    counts = verify_feas0_numerically()
    print("  points", counts)

    print("arithmetic lemmas…")
    eq = prove_u_eq(10)
    f_eq, opens, axs = check_nd(eq)
    assert not opens, opens
    assert val(u_pow(10)) == 1024 and val(nu(1024)) == 1024
    print("  u(10)=ν(1024) axioms", sorted(axs))
    le = prove_le_log_u(10)
    f_le, opens, _ = check_nd(le)
    assert not opens
    print("  10 ≤ log(u(10)) checked")
    # 8+8=16 as a smaller add check already inside u(3)
    prove_add(8, 8)

    allowed = set(FEAS_AXIOMS)
    rows = []
    print("Fact 4…")
    for name, builder, expect in fact4_targets():
        row = summarise(name, builder(), expect, allowed)
        show(row)
        rows.append(row)

    print("Fact 5…")
    from proofs import All, Imp, M, V, X, Add, ONE, Neg
    expect5 = Neg(All(X, Imp(M(V(X)), M(Add(V(X), ONE)))))
    row5 = summarise("Fact 5", prove_fact5(), expect5, allowed)
    show(row5)

    print("Fact 3…")
    row3 = summarise("Fact 3", prove_fact3(), Bot(), set(FACT3_AXIOMS))
    show(row3)

    print("cut-free LK…")
    from lk import assert_translation
    lk_rows = []
    for name, builder, expect in fact4_targets():
        info = assert_translation(builder(), expect)
        info["name"] = name
        print(f"  {name}: lk_lines={info['lk_lines']} raa={info['raa']}")
        lk_rows.append(info)
    info5 = assert_translation(prove_fact5(), expect5)
    info5["name"] = "Fact 5"
    print(f"  Fact 5: lk_lines={info5['lk_lines']} raa={info5['raa']}")
    info3 = assert_translation(prove_fact3(), Bot())
    info3["name"] = "Fact 3"
    print(f"  Fact 3: lk_lines={info3['lk_lines']} raa={info3['raa']}")

    print("detour rejected…")
    bad = deliberate_detour()
    check_nd(bad)
    fails = normal_failures(bad)
    assert fails, "detour was accepted"
    print("  ", fails[0])

    print("thresholds…")
    from proofs import prove_feas_bot, prove_M_witness, AXIOMS
    from feaslib import derivation_terms, lam, alpha, pi, free_term

    def measure(node):
        formula, opens, axioms = check_nd(node)
        failures = normal_failures(node)
        if opens:
            raise NDError("open")
        if failures:
            raise NDError("not normal")
        sizes = max_sizes(node)
        terms = derivation_terms(node)
        extrema = {}
        for key, measure_fn in (("lambda", lam), ("alpha", alpha), ("pi", pi)):
            best = max(terms, key=lambda t: (measure_fn(t), -serial(t)))
            closed = not free_term(best)
            extrema[key] = {
                "root": best[0],
                "lambda": lam(best),
                "alpha": alpha(best),
                "pi": pi(best),
                "value": val(best) if closed else None,
            }
        return {
            "dag_lines": len(dag_nodes(node)),
            "tree_nodes": tree_nodes(node),
            "lambda": sizes["lambda"],
            "alpha": sizes["alpha"],
            "pi": sizes["pi"],
            "axioms": sorted(axioms),
            "extrema": extrema,
            "doub": _count_doub(node),
            "conclusion_bot": formula == Bot(),
        }

    bots = {}
    for c in (1, 2, 3, 10):
        height = 1 << c
        row = measure(prove_feas_bot(c))
        expect_l = 1 << height
        expect_a = (1 << (height + 1)) + 1
        expect_p = 4 * expect_l + 3
        assert row["conclusion_bot"]
        assert row["lambda"] == expect_l, (c, row["lambda"], expect_l)
        assert row["alpha"] == expect_a, (c, row["alpha"], expect_a)
        assert row["pi"] == expect_p, (c, row["pi"], expect_p)
        assert row["doub"] == height, (c, row["doub"], height)
        # JSON cannot store 2**1024 comfortably? It can; it's a number.
        bots[str(c)] = {
            "height": height,
            "value_threshold": expect_l,
            "dag_lines": row["dag_lines"],
            "tree_nodes": row["tree_nodes"],
            "lambda": row["lambda"],
            "alpha": row["alpha"],
            "pi": row["pi"],
            "doub_instances": row["doub"],
            "extrema": row["extrema"],
        }
        print(
            f"  bot c={c}: dag={row['dag_lines']} tree={row['tree_nodes']} "
            f"λ={row['lambda']} α={row['alpha']} π={row['pi']} doub={row['doub']}"
        )

    witnesses = {}
    for n in (0, 1, 2, 5, 10):
        node = prove_M_witness(n)
        formula, opens, axioms = check_nd(node)
        assert not opens and not normal_failures(node)
        sizes = max_sizes(node)
        if n == 0:
            # M(0) is witnessed by 1, whose log-log is not the power witness.
            witnesses[str(n)] = {
                "dag_lines": len(dag_nodes(node)),
                "tree_nodes": tree_nodes(node),
                **sizes,
                "doub_instances": _count_doub(node),
            }
        else:
            assert sizes["lambda"] == 1 << n
            assert sizes["alpha"] == 1 << (n + 1)
            assert sizes["pi"] == 4 * (1 << n)
            assert _count_doub(node) == n
            witnesses[str(n)] = {
                "dag_lines": len(dag_nodes(node)),
                "tree_nodes": tree_nodes(node),
                **sizes,
                "doub_instances": _count_doub(node),
            }
        print(f"  M(ν({n})): {witnesses[str(n)]}")

    used = set()
    for row in rows:
        used |= set(row["axioms"])
    used |= set(row5["axioms"])
    feas0_used = used - {"MAIN"}
    assert feas0_used == set(AXIOMS), sorted(set(AXIOMS) ^ feas0_used)

    out = {
        "feas0_numeric_points": counts,
        "fact4": rows,
        "fact5": row5,
        "fact3": row3,
        "lk_fact4": lk_rows,
        "lk_fact5": info5,
        "lk_fact3": info3,
        "detour_rejected": fails[0],
        "bots": bots,
        "m_witness": witnesses,
        "feas0_axioms_used": sorted(feas0_used),
    }
    path = HERE / "results.json"
    path.write_text(json.dumps(out, indent=2))
    print("wrote", path.name)


if __name__ == "__main__":
    try:
        main()
    except (NDError, AssertionError, Exception) as e:
        if type(e).__name__ not in ("NDError", "AssertionError", "LKError"):
            raise
        print(type(e).__name__ + ":", e)
        sys.exit(1)
