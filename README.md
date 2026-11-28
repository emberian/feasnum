# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with proof checkers that count and finite-stage semantics mechanised in Lean 4.

Alexander Esenin-Volpin proposed that the natural numbers are not one categorical series: there are concrete *feasible*
series (`K`, closed under a partial or step-graded successor and explicitly shorter than `10^12`), alongside longer
traditional series (`N`), with `+`, `·`, `2^x` partial rather than total on `K` and with syntactic/semantic
*identification* of occurrences treated as a timely, costed act rather than a free relation (`1961` pp. 202–212;
`1981` pp. 274–283).

Classically, in Parikh's one-sorted theory `T_1[θ]` ("`0` is feasible; if `n` is feasible so is `n+1`; `θ` is not
feasible", with `2^x` total and `Π_1` equations free), every closed `θ` yields `⊥` in a short proof. Wave one measured
that theory. Waves two and three build what Esenin-Volpin describes instead: several series, partial operations,
graded ranges, occurrence-based collation, and finite range models for set-theoretic deductions.

What remains open is in [`OPEN.md`](OPEN.md).

---

## What is established

Each item says what is proved or computed, by what, and what it amounts to with the domain names removed.

1. **A graded calculus in which feasibility of a series follows from a count of axioms
   ([`CALCULUS.md`](CALCULUS.md), [`lean/Feasnum/Graded.lean`](lean/Feasnum/Graded.lean)).** Lean 4.36.0, `Init` only.
   - Quantifier instantiation at a term `t` requires a derivation that `t` lies in the binder's range. The rule
     printed in wave one (premise: `t` denotes) is unsound for closed terms; the countermodel is a checked negative
     control.
   - `sound`: in every stage (series finite or all of ℕ). `stage_complete`: for a stage with finite series, the
     atomic diagram plus Carnap's exhaustion rule derives exactly the true closed sequents of the full first-order
     language. This is the textbook completeness of a diagram with domain closure. `hasLast_*`: truth in all finite
     stages is strictly more than derivability, so no completeness theorem for the class of finite stages can hold.
   - `reaches_iff`, `reach_needs_laws`: with no axiom about the length of `K`, "`K` reaches `n`" is derivable from the
     base `m` and successor axioms at grades `0..k−1` exactly when `n ≤ m + k`; with the successor axiom at every
     grade and every formula true whenever `N` is all of ℕ as further axioms, any derivation (a tree, with cuts) has
     at least `n − m` axiom leaves. Stripped: a theory with `k` unit-step axioms has a model whose short series is
     `0..m+k`, and soundness does the rest. `short_consistent`: `¬(K reaches θ)` can be added below that bound.
   - `doubling_*`: with addition granted at unit grade cost the bound is `(m+1)·2^k` and is attained; `2^1024` is
     reached with 1,024 axioms. The result therefore depends on refusing total `+` on the short series, as 1961
     p. 204 does, and 1981 p. 293 (ranges defined by iterating a majorant) gives it up.
   - What this vindicates in Esenin-Volpin and what it does not, and how the calculus relates to Mycielski's locally
     finite theories and to the alternative set theory, both read from the papers: `CALCULUS.md` §§3.1–3.2.

2. **Where the classical refutations fail in the Rust formulation, and the attack that sorting alone does not stop
   ([`MSPT.md`](MSPT.md), [`kernel/src/mspt.rs`](kernel/src/mspt.rs)).** `mspt_check` is a separate checker with a
   definedness premise and grades solved at the root; no translation to the Lean calculus is proved.
   - In a direct `K`-series translation the 124-line two-cut refutation and Ferrante–Rackoff fail at line 2 (`Step0`)
     on every finite segment and are ill-sorted at line 7; Solovay's truth-value graph fails at line 7 on `[0,0]`.
   - Granting an *ungraded* total successor on `K`, traditional arithmetic on `N` and a total inclusion yields closed
     `⊥` in 351 guarded lines. Grading the successor (1981 pp. 280–282) blocks it.
   - Conditional `0 + b = b`, `S(a) + b = S(a + b)`, associativity, monotonicity and commutativity on `[0,3]` take
     123, 178, 237, 292 and 391 DAG lines from guarded local rules.

3. **Occurrence collation does not make the contradiction apparent ([`APPARENT.md`](APPARENT.md),
   [`kernel/src/apparent.rs`](kernel/src/apparent.rs)).** Without hash-consing, with part-by-part identity
   certificates, the 124-line refutation writes 2,988 tokens and 618 certificates and pairs `F(θ)` with `¬F(θ)` in 14
   ticks (`θ = 2^{2^{S^{10}0}}` has 13 symbols). The literal 1961 p. 211 arrow product gives 151 distinct arrow texts
   on the DAG and 300 on the tree. Only structural identification is modelled.
   - Shortest refutations ([`kernel/src/search.rs`](kernel/src/search.rs)): `2n + 4` is the minimum of `dag_lines`
     over `{Zero0, Step0, NotTheta}` for `1 ≤ n ≤ 7` **in the six-rule implication/universal calculus** (60.2M states
     at `n = 7`), by a search whose completeness is argued, not machine-checked. The byte figures `23, 60` are minima
     of the canonical encoder's output, not of all accepted encodings.

4. **Proof-size theorems about Sazonov's `FEAS` and Parikh's bound ([`LEAN.md`](LEAN.md)).**
   - `feas_metatheorem`: every **cut-free one-sided LK** refutation of the 14-axiom `FEAS` contains a term with at
     least `2^1024` leaves. It is not a theorem about every normal natural deduction.
   - With cuts the bound goes: 1,024 bounded existential cuts whose bounds mention earlier eigenvariables give a
     refutation whose largest term has 1,026 leaves, and a single cut with a closed bound gives `2^512`
     ([`reviews/grok-sazonov-1995.md`](reviews/grok-sazonov-1995.md) §7, checked scripts in
     [`reviews/sazonov/`](reviews/sazonov/)).
   - `parikh_22a/b`: the repaired counting argument, taking a numerical elimination trace as hypothesis. The
     translation from a `T_1` proof to such a trace is not mechanised.

5. **Set theory: what goes through in finite ranges and where the 1961 sketch breaks ([`ZF.md`](ZF.md),
   [`kernel/src/zf_checks.rs`](kernel/src/zf_checks.rs), [`lean/Feasnum/ZfTransfer.lean`](lean/Feasnum/ZfTransfer.lean)).**
   - Checked derivations with computed finite cuts: singleton and pair projections, a listing of the union
     `{a1,a2} ∪ {b1,b2}` in the pure language (438 lines; one fixed example, not a construction for arbitrary finite
     sets), bounded Power and Separation, term-witnessed Replacement, graded Infinity.
   - The 1961 Replacement proviso `u ≡_* v` is identity once exact pairs exist, so the system printed in 1961 is one
     that Scott's theorem places inside Zermelo set theory; the 1960 and 1970/1981 systems with the symbol `q` do
     derive coextensional Replacement. (Scott's paper was not obtained; see `OPEN.md`.)
   - Extensionality costs no grade: the bisimulation quotient preserves degree (`sim_deg`, `sim_iff_ext`).
   - Replacement in graded ranges holds exactly for matrices of bounded degree growth (`replacement_iff`,
     `fixed_cost_iff`); a recursively defined function that doubles bracket depth is outside every weight constraint
     of difference form (`T_graded_iff`).
   - `(Ext)` for all formulas holds only when the ranges coincide; for clause-A successor presentations it is sound
     exactly when redundant; uniform shift fails for an `∃∀` sentence at every bound.

### State (2026-11-28, end of wave three)

- The merged `dev` tree was built on a build box: `lake build` and `lake env leanchecker Feasnum` for `lean/` (four
  modules, 67 printed axiom sets, nine negative controls), `cargo build --release --bins` for `kernel/`, and all four
  `--teeth` suites exit 0. Outputs of every report behind a number in items 2, 3 and 5 are in [`replay/`](replay/).
- Waves one and two were written by GPT-6.2 Astra, Gemini 4 Carbon, Grok and Kimi (attribution below). Wave three
  (Claude Fable 5.2 with three subagents) rebuilt the Lean calculus, added the ZF transfer results and the source
  notes on Mycielski and the alternative set theory, replayed the Rust artifacts, and corrected the claims that two
  read-only audits ([Devin](reviews/devin-wave2-audit.md), [Grok](reviews/grok-wave2-audit.md)) and a third on the
  new Lean file ([Devin](reviews/devin-wave3-graded-audit.md)) found to exceed the artifacts.

---

## Repository map

| Path | Contents |
|---|---|
| [`OPEN.md`](OPEN.md) | The hard things that remain open. |
| [`CALCULUS.md`](CALCULUS.md) | The graded calculus, its stages and theorems, what they vindicate, the relation to Mycielski and AST, and the occurrence-collation specification. |
| [`MSPT.md`](MSPT.md) | Pure-`K` failure lines, 351-line two-sorted `N`-bypass, graded Peano addition/order costs, and sequential vs. parallel reuse. |
| [`APPARENT.md`](APPARENT.md) | Occurrence-collation replay (`14` final ticks on `2^1024`), literal 1961 $F_p, G_p, H_p$ (`151` DAG arrows), and `search.rs` minima for the six-rule calculus. |
| [`LEAN.md`](LEAN.md) & [`lean/`](lean/) | Lean 4.36.0 proofs, `Init` only (`Graded`, `Sazonov`, `Parikh`, `ZfTransfer`) and `#tooth` negative controls. |
| [`ZF.md`](ZF.md) | Reconstruction of `F(D_l, K_l)` (1961–1981), positive finite-range theorem, one pure `{∈, =}` union listing, where the transfer to ZF breaks, and `Q6`–`Q7` results. |
| [`STEP.md`](STEP.md) & [`HORSESHIT.md`](HORSESHIT.md) | Classical compression axes (`Q1`, `Q1b`, `Q3c`), Wave-1 framing audit, and Parikh 1971 §2 scan defects. |
| [`QUESTIONS.md`](QUESTIONS.md), [`DESIGNS.md`](DESIGNS.md), [`MAP.md`](MAP.md) | Problem ledger (`Q1`–`Q11`) with status, five baseline designs, and literature map. |
| [`kernel/`](kernel/) | Rust workspace providing four binaries: `feasnum-kernel`, `mspt_check`, `apparent_check`, and `zf_check` (each with `--teeth`). |
| [`artifact/`](artifact/) | Seed Python reference checker for `T_1[θ]` (`python3 artifact/feas.py --teeth && python3 artifact/feas.py`). |
| [`replay/`](replay/) | Captured outputs of every Rust and Python report, with command and commit. |
| [`reviews/`](reviews/) | Cross-family studies, critiques, MM0 graded proof certificates ([`reviews/mm0/`](reviews/mm0/)), and Sazonov/Parikh/Kimi scripts. |
| [`sources/`](sources/) | Primary-source notes (`00`–`52`), including Mycielski 1981/1986 ([`51`](sources/51-mycielski-1981-1986.md)) and the alternative set theory ([`52`](sources/52-vopenka-ast.md)) read from the papers. |

---

## Primary-source reading & model attribution

- **Read from page scans directly:**
  - *Gemini 4 Carbon:* Parikh 1971 pp. 498–501; Esenin-Volpin 1961 pp. 202–212; Esenin-Volpin 1981 pp. 274–283.
  - *GPT-6.2 Astra:* Esenin-Volpin 1961 pp. 201–223 (all 23 pp., French transcription of clauses A–L in [`reviews/astra-zf-1961-1981.md`](reviews/astra-zf-1961-1981.md)); Esenin-Volpin 1970 pp. 35–36, 42–43 (with pp. 29–43 in OCR); Esenin-Volpin 1981 pp. 286–295, 302, 306 (with pp. 274–310 in OCR, plus p. 277 scan in [`reviews/astra-wave2-critique.md`](reviews/astra-wave2-critique.md)); Geiser 1975 pp. 95–97; Parikh 1971 pp. 499–502 ([`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md)).
- **Read in full text / partial text:**
  - *Gemini 4 Carbon:* Haniková 2026 (`arXiv:2603.02859`, all 16 pp.); Eberl 2022 (`arXiv:2208.13732`, all 16 pp.); Parikh 1971 §§1–4 text; Sazonov 1995 §§3–4 (lines 350–800); Pudlák 1998 §§3.2–4.2; Dragalin 1985 pp. 58–59; Orevkov 1990 pp. 242–243 (Theorem 1); all notes in `sources/`. (Mycielski 1981/1986 were read in wave two only via abstracts and Eberl 2022; see Claude Fable 5.2 below.)
  - *GPT-6.2 Astra:* Author of `mspt.rs`/`mspt_check.rs`/`MSPT.md` (Pass 1 + Pass 2), `apparent.rs`/`search.rs`/`apparent_check.rs`, `lean/Feasnum/{Sazonov,Parikh}.lean` and the superseded `MsptSemantics.lean`/`RangeAudit.lean`, the first `LEAN.md`, `zf_checks.rs`/`zf_check.rs`/`ZF.md` (Pass 1 + Pass 2), and [`reviews/astra-wave2-critique.md`](reviews/astra-wave2-critique.md) + [`reviews/mm0/`](reviews/mm0/) + [`reviews/sazonov/bounded_cuts.py`](reviews/sazonov/bounded_cuts.py).
  - *Grok:* Sazonov 1995 full author text + 14-axiom `FEAS_0` / cut-free `LK` suite ([`reviews/grok-sazonov-1995.md`](reviews/grok-sazonov-1995.md), [`reviews/sazonov/`](reviews/sazonov/)).
  - *Kimi:* `Q2a` upper-bound schemas (`19`-line `S^8 0` witness) and `Q8a`–`Q8b` conformance thresholds ([`reviews/kimi-q2-q8.md`](reviews/kimi-q2-q8.md)).
  - *Claude Fable 5.2 (wave three, with three subagents):* Mycielski 1981 and 1986 in full, the axioms and theorems
    from page images; Sochor I and III and Pudlák–Sochor 1984 in full, Sochor II in part (Vopěnka's 1979 book was not
    obtained); Esenin-Volpin 1960 pp. 32–34, 107, 1961 pp. 201–209 and 1981 pp. 284–310 for the transfer to ZF
    (Scott 1961 was not obtained). Author of `lean/Feasnum/{Graded,ZfTransfer}.lean`, `OPEN.md`, `replay/`,
    `sources/51`–`52`, `reviews/sazonov/closed_bound_cut.py`, and the wave-three revisions of the documents.
  - *Claude:* Seed problem framing (`START.md`, `DESIGNS.md`, `MAP.md`, `artifact/`, `sources/01`–`48`) and Wave-1 review steer.
