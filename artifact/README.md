# artifact: the contradiction, written out and counted

`feas.py` is a small proof checker (under 500 lines of Python) for minimal first-order natural deduction over {0, S, +, 2^x, F, =} which
computes, for any derivation it accepts, every size measure the literature uses. `THEORY.md` has the axioms.
Three generators build the refutation of "F(0), F closed under successor, ¬F(θ)" in three ways.

    python3 artifact/feas.py            # the table below, about 4 s
    python3 artifact/feas.py --teeth    # seven things the checker must reject; exit status 0 iff all rejected

No dependencies. Nothing here is a design decision for the kernel; it is a fixed point to measure designs against.

## The three derivations

**direct**, θ = S^n 0. F(0), then n times: instantiate Step0, detach.

**boolos chain**, θ = S^(2^m) 0. Chained implications L₀ → L₁ → … → L_m with L_j := ∀x (F(x) → F(S^(2^j) x)), using
Step0 once (n = 1) and no arithmetic axioms. Exposes the off-by-one rank defect in Parikh's printed Definition 2.3:
every instantiated body has r₀ = 0 quantifiers while repaired rank is r = 1.

**unfolded**, θ = 2^(S^n 0). The same thing with the lemma "F(t) ⊢ F(t + 2^j)" expanded at every use into two copies
of the lemma for j−1. F never appears under a quantifier that is not an axiom's. Normal.

**cut levels**, θ = exp^h(S^n 0). h relativisations I₁ … I_h (see `THEORY.md`), four lemmas per level, n detachments
at the top level, h steps down.

## Counts, as functions of the bound

Fitted to the checker's output and verified on the grid h ≤ 5, n ≤ 11 and on the rows below.

| schema | val(θ) = m | lines (DAG) | n = uses of F(x)→F(Sx), tree form | r | normal |
|---|---|---|---|---|---|
| direct | n | 2n + 4 | n = m | 0 | yes |
| unfolded | 2^n | 13·2^n + 7 | 2^n = m | 0 | yes |
| one cut level | 2^n | 2n + 46 | 1 | 2 | no |
| h ≥ 2 cut levels, n ≥ 1 | exp^h(n) | 57h + 2n − 10 | 1 | 2^(h+1) − 2 | no |
| h ≥ 2 cut levels, n = 0 | exp^h(0) | 57h − 26 | 1 | 3·2^(h−1) − 2 | no |

"lines" is the number of distinct rule applications when a lemma is written once. Unfolded to a tree the cut-level
derivations are larger (the `tree` column) but still polynomial in h and n.

Measured rows (columns as in `feas.py`'s docstring; `tree` is Dragalin's v(π), `l_F` is Orevkov 1990's distinct
F-formula count, `r0` is Parikh's printed Definition 2.3 count, `r` counts the outer bound quantifier, `symbols` is the
total size of all line conclusions with formulas written out in full, `fmax` the largest single formula, `term` the
largest term, `det` the number of I-then-E detours):

    schema                 theta          lines      tree    l_F      n     k  r0   r   term   symbols    fmax  det
    direct                 S^1024 0        2052      3075   2051   1024     0   0   0   1025   1581582    2052    0
    boolos chain           S^1024 0         106       116     58      1    21   0   1   1025     21004    1549   10
    unfolded               2^12           53255     73730  40964   4096     0   0   0    106   6144139     425    0
    one cut level          2^1000          2046     21030   2036      1  3002   2   3   1004   1532955    2018 1001
    2 cut levels           exp^2(10)        124       525    101      1    73   6   7     17      2494      66   16
    5 cut levels           exp^5(0)         259       730    204      1   100  46  47     16     14287     329   23
    16 cut levels          exp^16(0)        886      7605    699      1  1112 98302 98303 49  30964751  688121   89

## What the table says

1. **¬F(2^1024) is refuted in 124 lines and 2494 symbols**, largest formula 66 symbols, largest term 17 symbols
   (θ itself), with F closed under successor only. So "the contradiction needs more than 2^1000 steps" is true of
   normal derivations and of derivations with r = 0, and false otherwise. Sazonov's bound value, Parikh's logic.
2. **In the short derivations the successor axiom is used once.** Parikh's n is 1; the whole weight of his bound
   n·e*(r, ½k(k+1)) ≥ m is carried by the tower in r. The checker verifies the inequality for every row.
3. **For r = 0 Parikh's bound is exact**: n = m in both normal derivations, and n ≥ m is what 2.2a says.
4. **Lines stay linear in the tower height, symbols do not.** One more exponential costs 57 lines and doubles the
   formulas: `fmax` and r grow like 2^h. A tower of height 16 has 886 lines and 31 million symbols. A measure that
   counts lines makes towers cheap; a measure that counts symbols of fully written formulas makes each exponential cost
   a factor of two; a measure that lets formulas be shared as a DAG (Sazonov's "abbreviation of formulas") makes them
   cheap again. This is the choice `QUESTIONS.md` Q1 is about.
5. **Term size does not see the problem.** The largest term in the 124-line refutation is θ. Bounding term size alone
   constrains nothing without normality; bounding normality alone leaves the 2^n-line refutation. Sazonov needs both.
6. **The printed Theorem 2.2a fails at k = 0** (`THEORY.md`). The checker uses the repaired factor.

## What the checker is and is not

- A `Thm` can be created only by the six rule functions; the measures are recomputed from the finished DAG. The
  generators are not trusted.
- Formulas are hash-consed, so the identification of A with A′ in →E is a pointer comparison. That is the standard
  kernel shortcut and exactly the step Esenin-Volpin says must be paid for. The `collate` measure records what it
  would cost in symbols if it were not free.
- ∀E refuses capture instead of renaming; the generators choose names to avoid it.
- Equality has only the listed axioms; there is no rewriting, no built-in congruence.
- It is not a proof of any lower bound. It exhibits upper bounds and checks one inequality on them.
- It is Python. A kernel one would trust is in `DESIGNS.md`.

## Not done

- Sazonov's FEAS with Facts 4 and 5 as derivations (needs ∃, ∨-free classical reductio and a pinned FEAS₀).
- Parikh's T₂ (F closed under + and ·) and the check of Theorem 2.2b's double-exponential slack.
- Searching for shorter refutations: 57 lines per level and the constants are what this construction gives, not
  minima. Dean 2018 reports 6⌈log₂ m⌉ + 6 Fitch lines for the one-level case via Boolos; the measures differ.
- The same schema in Orevkov's relational language (P(x,y,z) for x + 2^y = z), where his 41k + 7 is the comparison.
