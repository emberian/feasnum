# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with a proof checker that counts.

Alexander Esenin-Volpin proposed that the natural numbers are not one series. There are *feasible* numbers
(осуществимые, réalisables), closed under successor, which do not reach 10¹², and from 1959 to 1995 he claimed that
on this basis one can prove ZF consistent. Classically the theory "0 is feasible; if n is feasible so is n+1; θ is not
feasible" is inconsistent for every closed term θ. What the contradiction costs depends on what is counted, and the
whole subject is in that dependence. Making it precise needs a logic where the size of a proof is part of what a proof
is. A proof checker already counts.

The programme was never completed and never refuted. The reviewers of 1962–1975 say they could not reconstruct the
argument; none exhibits an error; Kreisel argues that as described it cannot work; the author says where the holes are.

## What the reading and the kernel changed

The first version of this README said the contradiction needs "a derivation with more than 2^1000 steps". That is true
of one kind of derivation, and false of almost every other:

- **Normal derivations, or F never under a quantifier.** The successor axiom must be used `val(θ)` times (`artifact/`
  and `kernel/`: `13·2^n + 7` DAG lines for `θ = 2^n`, with `2^n` uses of `Step0`).
- **With cut on formulas that quantify over F.** `¬F(2^1024)` is refuted in **124 DAG lines** (`1797` bytes in the
  `FNP1` binary proof stream), largest formula 66 symbols, with `F` closed under successor only. Even on unary stroke
  numerals `S^n 0`, the direct `2n + 4`-line chain ceases to be minimal at **`n = 8`**: proving the 4-step lemma
  `∀x(F(x) → F(S^4 x))` once refutes `¬F(S^8 0)` in **19 DAG lines** (`164` bytes vs `165`, `139` symbols vs `178`).
- **Writing formulas out in full as unshared trees does not save `2^1024` or `2_16` (`Q1b`, `Q3c`).** Although no
  single-occurrence *unary* context without `↔` can define the Solovay step (Polarity Obstruction, `STEP.md` §2), both
  Ferrante–Rackoff (`↔`) and Solovay's 2-argument truth-value graph `Ψ_k(x, v)` in pure `{→, ⊥, ∀}` compress a height-`h`
  exponential tower `2_h` to **`O(h)` DAG lines, `r = O(h)` quantifiers (`94` and `278` at `h = 16`, down from `98,303`),
  and `O(h²)` total unshared formula symbols** (`704,423` vs `30,964,751` at `h = 16`), machine-checked in `kernel/`.
- **Parikh 1971 (`sources/10-parikh-1971.md`)** has four separate defects in the printed statement and proof of
  Theorem 2.2a/2.2b (pp. 499–501): `k = 0` gives `0`; Definition 2.3 omits the outer quantifier from `r(P)` (refuted in
  tree form on `S^1024 0` with `n = 1, k = 21, r_0 = 0`); even at true Hilbert–Bernays `ε`-rank `R = 1`, branch copying
  follows Sylvester's sequence `2, 6, 42, 1806 > 2^10` and requires a height-`2R` majorant `W_R(k)`; and `A_0 = [2, 4)`
  in 2.2b omits `0` and `1`. Nor does Parikh's bound survive open DAG sharing (`n_dag = 1, k_dag = 0, r = 0` refutes
  every `S^m 0` in his `∃`-calculus).
- **Sazonov 1995 (`sources/11-sazonov-1995.md`)** puts `¬F(2^1000)` in the axiom and bans modus ponens (`cut`): every
  *normal* proof of `⊥` in `FEAS` contains a *term* of at least `2^1024` symbols, while proof length is unrestricted.
- **Esenin-Volpin's two conditions (`1961` Condition II vs `1981` `wdc`) do opposite things (`kernel/`):** closing
  substitution arrows under cut reduction (`clos0`) produces **`16, 256, 4096`** ground `Step0` instances on `one cut
  level` (`2^4, 2^8, 2^12`), matching the normal form to the exact integer (`2^1024` on the 124-line proof), whereas
  1981's static C-cycle check (`wdc`) catches DAG lemma reuse (`CYC`) yet stays `O(n + h)` on trees once `+` and `2^x`
  are primitive. See [`HORSESHIT.md`](HORSESHIT.md) for a candid audit of where every design hides its postulate.

## What is here

| | |
|---|---|
| [`sources/`](sources/) | Thirty-four primary-source notes: exact citations, Russian/French excerpts with glosses, scan checks, and what a counting kernel takes from each. [`00-the-find.md`](sources/00-the-find.md) started the repo. |
| [`STEP.md`](STEP.md) | Resolution of `Q1`, `Q1a`–`Q1c`, and `Q3c`: the four compression axes, the Polarity Obstruction theorem, single-occurrence Ferrante–Rackoff and Solovay truth-value-graph constructions, DAG `ε`-translation analysis, and kernel data structures/failure modes. |
| [`HORSESHIT.md`](HORSESHIT.md) | Candid audit of what is broken, circular, or smuggled in by fiat across all five ultrafinitist designs, Parikh 1971 §2, Esenin-Volpin's `ZF` sketch, uncosted `Π_1` equations, and our own earlier drafts. |
| [`QUESTIONS.md`](QUESTIONS.md) | The concrete research questions (`Q1`–`Q9`), updated with `sources/20`–`25`, Orevkov 1990 Theorem 1, and scan-verified Parikh §2 findings. |
| [`DESIGNS.md`](DESIGNS.md) | Five designs for a kernel that counts (`ZF_n` byte stream, Sazonov normal + term size, Esenin-Volpin collation/arrows, bounded linear exponentials, finite HF pseudo-models). |
| [`MAP.md`](MAP.md) | Who has worked on this since and what each left open; the forum threads and their strongest objections. |
| [`kernel/`](kernel/) | Zero-dependency Rust multi-measure proof checker (`Arena`, natural-deduction verifier, `FNP1` LEB128 binary stream encoder/verifier, 1961 Condition II arrow-closure evaluator, 1981 Tarjan `wdc` C-cycle checker, single-occurrence tower refutations up to `h = 16`, `T_2` normal squaring, and Kreisel's three failures). `cargo run --release -- --teeth && cargo run --release`. |
| [`artifact/`](artifact/) | Zero-dependency Python reference checker (`python3 artifact/feas.py --teeth && python3 artifact/feas.py`). |

Sources by number: 01–09 Esenin-Volpin (1959, 1960, 1961, 1964, 1970, 1981, 1995), the reviews, Neretin. 10–11 Parikh,
Sazonov. 20–25 Gandy, Isles, Geiser, Dragalin, Orevkov 1990. 30–36 Nelson, Buss, Pudlák, Orevkov 1982, Carbone.
40–48 Dummett, Wright, Magidor, Gaifman, Dean, Kornai, Van Bendegem, Mannucci–Cherubin, Zeilberger.

Most of the Esenin-Volpin scans are collected by Yu. Neretin at
http://www.mat.univie.ac.at/~neretin/esenin/volpin1.html.

## Connections to sister repositories

`feasnum` isolates in miniature a design tension that runs across several sibling systems:

- **[`minidregg`](https://github.com/emberian/minidregg)** — *Constructive refusal, `World.admit`, and budgeted grants.*
  In `minidregg`, one Lean admission function (`World.admit`) admits a signed transition with a receipt or refuses it
  naming the violated law clause and a passing bound (`can --any`), while `TokenCensus/` enforces that capability/proof
  constructors are minted only inside their kernel module with planted forgeries required to fail. `feasnum`'s budgeted
  judgement `T ⊢[μ ≤ B] A` is the proof-theoretic analogue: derivations carry a multi-dimensional cost receipt
  `(bytes, lines, term_max, clos0, wdc)`, planted invalid rules fail `--teeth`, and [`DESIGNS.md`](DESIGNS.md) Design 4
  (`!_p A`, bounding how many times a hypothesis may be contracted) mirrors narrow resource-bounded capability grants for
  resident agents.
- **[`dregg` (`breadstuffs`)](https://github.com/emberian/dregg)** — *Constructive knowledge as a verifiable witness,
  succinct vs. cut-free replay, and unpriced-parameter bugs.* `dregg` treats capabilities as constructive knowledge
  ("exhibiting a witness that verifies") and pairs cheap coordination turns with STARK-proved state transitions over
  [`plonky3-recursion`](https://github.com/emberian/plonky3-recursion). The contrast in `kernel/` between `unfolded
  normal` (`866,852` bytes at `2^12`) and `one cut level` (`872` bytes, `clos0 = 4096`) is the logical shadow of naive
  replay vs. recursive proof compression—and `feasnum`'s `Q1`/`Q3e` lesson (leave any axis unpriced, such as `Π_1`
  helper equations or non-atomic `⊥_c`, and arbitrary work hides inside it) is the proof-complexity twin of
  `plonky3-recursion` commit `52e1fab` (where an unbound prover-supplied `num_queries = 1` collapsed FRI soundness).
- **[`obend`](https://github.com/emberian/obend)** & **[`svenvs`](https://github.com/emberian/svenvs)** — *Quantitative
  document laws, linear interaction nets, anti-vacuity teeth, and the Gödel/Löb self-verification ladder.* `obend`'s
  declarative frontmatter bounds (`law short: new.words <= 20`) and standalone `obend verify` receipts parallel `kernel/`'s
  `FNP1` budgeted proof streams; `obend`'s linear interaction-combinator leaf kernels and resource-graded `Core4` rows
  align directly with Carbone's contraction-cycle criterion (`Design 4`); `#upt_tooth` kernel mutation gates match our
  executable witness + `--teeth` discipline; and `Obend/Judge/SvenvsCorrigibility.lean` + `svenvs` (self-upgrading
  behind a frozen root checker to sidestep Löb's obstruction) connect directly to `QUESTIONS.md` `Q9`: computing the
  concrete polynomial exponent `c` in Pudlák's `T ⊢[N^c] Con_T[N]` for `stream.rs`'s verifier.

## Directions from here

1. **Zero-dependency Lean 4 mechanisation with `#tooth` gates (`lean/`, `Q3b`, `Q4a`–`Q4c`).** Pin `FEAS_0` as an
   explicit finite `Π_1` list, prove Sazonov's metatheorem (`Normal FEAS ⊥ → termSize d ≥ 2^1024`) in pure Lean 4 core
   with zero Mathlib, inhabit `FEAS` with machine-checked normal derivations of Facts 3–5 so consistency is non-vacuous,
   and mechanise the repaired Sylvester/tower majorant `W_R(k)` for Parikh Theorem 2.2a.
2. **Proof-skeleton unification & Pareto-minimal contradictions (`kernel/src/search.rs`, `Q2a`).** Pair Robinson
   first-order unification over proof skeletons (`Orevkov 1982 Lemma 4`) with byte/symbol branch-and-bound (`ena` /
   `rustc-hash` in an opt-in search crate, keeping the `kernel/` verifier zero-dependency) to turn best-found schemas on
   `T_1[S^n 0]` and `T_1[2^n]` into certified global minima.
3. **Empirical HF pseudo-models on real `ZF` proofs (`Design 5` + SAT/SMT, `Q6`–`Q7`).** Parse actual `ZF` derivations
   from Metamath's `set.mm`, translate them to Hilbert–Bernays `ε`-form, and use an external SAT/SMT solver (`cadical` /
   `bitwuzla` / `z3`) to find minimal finite HF pseudo-models `(M, v)` and plot `|M_min|` against proof lines `l`,
   testing Kreisel and Ehrenfeucht's 1967 conjecture on real proofs rather than toy schemas.
4. **Reconstruction of Esenin-Volpin's `ZF` clauses and finite `D_l` model checker (`ZF.md`, `Q6a`–`Q6e`, `Q7a`–`Q7c`).**
   Implement the finite HF structure `D_l` with hidden singleton/empty atoms (`j` vs `m - j`), verify which `ZF⁻` axioms
   hold vs. fail at the rank cutoff, check the sharp `2^l - 1` arrow-composition stroke bound, and exhibit the exact
   1981 border-of-satisfaction failure of `(Ext)`.
5. **Concrete `Con_T[N]` self-check exponent (`Q9` ↔ `svenvs` / `obend`).** Arithmetise the 300-line `FNP1` binary
   stream verifier (`kernel/src/stream.rs`) and determine the exact degree `c` of the polynomial `N^c` at which `T`
   certifies its own budget-`N` consistency.
