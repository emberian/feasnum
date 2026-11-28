"""Check the supplied MMB and repeat three negative controls with both tools."""
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RS, C = sys.argv[1:] if len(sys.argv) > 1 else ("mm0-rs", "mm0-c")


def check(args, data, expect_success):
    proc = subprocess.run(args, input=data, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if (proc.returncode == 0) != expect_success:
        raise SystemExit(f"unexpected result {proc.returncode} for {args}: {proc.stdout.decode()}")
    return proc.returncode


def mutate(source, old, new):
    assert source.count(old) == 1, old
    return source.replace(old, new)


spec = (HERE / "graded.mm0").read_text()
proof = (HERE / "graded.mm1").read_text()
with tempfile.TemporaryDirectory() as work:
    folder = Path(work)
    script = folder / "graded.mm1"
    binary = folder / "graded.mmb"
    check([C, str(HERE / "graded.mmb")], spec.encode(), True)
    script.write_text(proof)
    check([RS, "compile", "-W", str(script), str(binary)], None, True)
    check([C, str(binary)], spec.encode(), True)
    print("packaged and rebuilt proofs accepted")
    for label, old, new in [
        ("denotation", "(e: $ line nil (existsK (succ (vr x))) $)", "(e: $ line nil (allP x) $)"),
        ("strict edge", "sealed (weights z (up z))", "sealed (weights z z)"),
        ("multiplicity", "(join instanceLog instanceLog)", "instanceLog"),
    ]:
        edit = mutate(proof, old, new)
        if label == "strict edge":
            # Both weights are now zero and both fit the ambient cap of one.
            edit = mutate(edit, "(leMore leRefl) leRefl);", "(leMore leRefl) (leMore leRefl));")
        script.write_text(edit)
        rs = check([RS, "compile", "-W", str(script), str(folder / "bad.mmb")], None, False)
        c = check([C, str(binary)], mutate(spec, old, new).encode(), False)
        print(f"{label}: elaborator exit {rs}, verifier with altered public spec exit {c}")
