#!/bin/sh
# Replays every artifact whose numbers are quoted in MSPT.md, APPARENT.md, STEP.md and README.md.
# One file per command under replay/: first line the command, second the commit, then the
# combined stdout and stderr, last line the exit status.
#
#   cd kernel && cargo build --release --bins && cd ..
#   sh replay/run.sh <commit> quick      # binaries' reports and teeth, Python checks
#   sh replay/run.sh <commit> search     # the bounded searches (the n = 7 run is the long one)
#
# PYTHON selects the interpreter (default python3). bounded_cuts.py needs 3.14 or later.
set -u
commit=$1
what=$2
out=replay
bin=kernel/target/release
py=${PYTHON:-python3}
mkdir -p "$out"

rec() { # rec <file> <shown command> <real command...>
    file=$out/$1.txt; shown=$2; shift 2
    { echo "\$ $shown"; echo "commit $commit"; } > "$file"
    "$@" >> "$file" 2>&1
    echo "exit $?" >> "$file"
}
kernel() { # kernel <file> <binary> [args...]
    file=$1; b=$2; shift 2
    rec "$file" "cargo run --release --manifest-path kernel/Cargo.toml --bin $b${*:+ -- $*}" "$bin/$b" "$@"
}
pyrun() { # python <file> <args...>
    file=$1; shift
    rec "$file" "python3 $* ($($py --version 2>&1))" "$py" "$@"
}

case $what in
quick)
    kernel feasnum-kernel feasnum-kernel
    kernel feasnum-kernel-teeth feasnum-kernel --teeth
    kernel mspt_check mspt_check
    kernel mspt_check-teeth mspt_check --teeth
    kernel apparent_check apparent_check
    kernel apparent_check-teeth apparent_check --teeth
    # Writes plus identity certificates with no arrow products (the default run adds the products).
    kernel apparent_check-case-cuts-2-10-dag apparent_check --case cuts 2 10 dag id
    kernel apparent_check-case-cuts-2-10-tree apparent_check --case cuts 2 10 tree id
    kernel apparent_check-search apparent_check --search
    pyrun closed_bound_cut -B reviews/sazonov/closed_bound_cut.py
    pyrun feas -B artifact/feas.py
    pyrun feas-teeth -B artifact/feas.py --teeth
    pyrun check_feas -B reviews/sazonov/check_feas.py
    pyrun bounded_cuts -B reviews/sazonov/bounded_cuts.py
    ;;
search)
    s() { kernel "search-$1-$2" apparent_check --search "$@"; }
    for n in 0 1; do s symbols $n; s bytes $n; done
    for n in 0 1 2 3 4; do s tree $n; done
    for n in 2 3 4 5 6; do s prop-tree $n; done
    for n in 2 3 4 5 6 7 8; do s prop-dag $n; done
    for n in 0 1 2 3 4 5 6; do s dag $n; done
    # Upper bound only at n = 8 (budget 0 scans nothing): the 19-line witness against 2n + 4 = 20.
    kernel search-dag-8-upper apparent_check --search dag 8 0
    s dag 7
    ;;
*) echo "usage: sh replay/run.sh <commit> quick|search" >&2; exit 2 ;;
esac
