# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with proof checkers that count.

Alexander Esenin-Volpin proposed that the natural numbers are not one categorical series: there are concrete *feasible*
series (`K`, closed under a partial or step-graded successor and explicitly shorter than `10^12`), alongside longer
traditional series (`N`), with `+`, `·`, `2^x` partial rather than total on `K` and with syntactic/semantic
*identification* of occurrences treated as a timely, costed act rather than a free relation (`1961` pp. 202–212;
`1981` pp. 274–283).

Classically, in Parikh's one-sorted theory `T_1[θ]` ("`0` is feasible; if `n` is feasible so is `n+1`; `θ` is not
feasible", with `2^x` total and `Π_1` equations free), every closed `θ` yields `⊥`, and what the contradiction costs
depends on what is counted. In Esenin-Volpin's own multi-series partial-term and occurrence-collation setting
([`CALCULUS.md`](CALCULUS.md)), the central questions are instead: **which exact premise of the 124-line Solovay
refutation fails first, when is a contradiction only *apparent*, and what does ordinary mathematics cost in a sound
finite-stage logic where `T_1`'s analogue has genuine finite models?**

---

## What is here

| Path | Contents |
|---|---|
| [`CALCULUS.md`](CALCULUS.md) | Specification of the positive **Many-Series Partial-Term & Arrow Calculus (`MSPT`)** (Beeson `LPT` + Esenin-Volpin 1981 semi-closed arrow weights + finite-stage semantics) and the **Occurrence-Based Collation Calculus** (testing real vs. apparent contradictions without hash-consing). |
| [`STEP.md`](STEP.md) | Analysis of the eighteen step measures along four compression axes (`Q1`), polarity obstruction for unary single-occurrence operators, Ferrante–Rackoff and Solovay signed-graph single-occurrence bounds (`Q1b`, `Q3c`), and `Q1c` DAG `ε`-translation analysis (with `∃`-eigenrule counterexample). |
| [`HORSESHIT.md`](HORSESHIT.md) | Audit of Wave-1's `T_1[θ]` framing bias, the four scan-verified defects in Parikh 1971 §2, `Q3e` non-polynomial conservation, the exact unclosed obligations in Esenin-Volpin's 1961–1981 `ZF` texts, and corrections to earlier drafts. |
| [`QUESTIONS.md`](QUESTIONS.md) | Research questions `Q1`–`Q9`, updated with `sources/20`–`25`, Orevkov 1990 Theorem 1, and cross-referenced findings. |
| [`DESIGNS.md`](DESIGNS.md) | Five candidate kernel judgements (`ZF_n` byte stream, Sazonov normal + term size, Esenin-Volpin collation/arrows, bounded linear exponentials, finite HF pseudo-models). |
| [`MAP.md`](MAP.md) | Literature map, FOM/MathOverflow debates, Vopěnka's AST, Mycielski's locally finite theories, and resource-bounded kernels. |
| [`kernel/`](kernel/) | Rust multi-measure proof checker (`Arena`, natural-deduction verifier, `FNP1` LEB128 stream encoder/verifier, 1981 Tarjan `wdc` DAG check, Ferrante–Rackoff and Solovay truth-value-graph tower derivations up to `h = 16`, `19`-line `S^8 0` cut witness, `T_2` normal squaring, and `Q8a` minimal 1-line failure witnesses). |
| [`artifact/`](artifact/) | Python reference checker for `T_1[θ]` (`python3 artifact/feas.py --teeth && python3 artifact/feas.py`). |
| [`reviews/`](reviews/) | Wave-1 primary-source studies and executable checkers by **GPT-6.2 Astra** (Parikh 1971 §2 scan audit; Esenin-Volpin 1961 clauses A–L French transcription + `D_l` finite checks), **Grok** (14-axiom `FEAS_0` + normal/cut-free `LK` proofs of Sazonov's Facts 3, 4, 5), and **Kimi** (`Q2a` upper-bound schemas + `Q8a`–`Q8b` thresholds). |
| [`sources/`](sources/) | Thirty-five source notes (`00`–`50`), including [`50-hanikova-2026-eberl-mycielski.md`](sources/50-hanikova-2026-eberl-mycielski.md) on Vopěnka's AST (`arXiv:2603.02859`), Eberl's dynamic potentialist semantics (`arXiv:2208.13732`), and Mycielski's `FIN(T)`. |

---

## Primary-source reading & attribution ledger

- **Read from page scans directly:**
  - *Gemini:* Parikh 1971 pp. 498–501; Esenin-Volpin 1961 pp. 202–212; Esenin-Volpin 1981 pp. 274–283.
  - *GPT-6.2 Astra ([`reviews/`](reviews/)):* Esenin-Volpin 1961 pp. 201–223 (all 23 pages, transcribing `F(D_l, K_l)`
    clauses A–L); Esenin-Volpin 1970 pp. 35–36, 42–43 (with pp. 29–43 in OCR); Esenin-Volpin 1981 pp. 286–295, 302, 306
    (with pp. 274–310 in OCR); Geiser 1975 pp. 95–97; Parikh 1971 pp. 499–502.
- **Read in full text / partial text:**
  - *Gemini:* Haniková 2026 (`arXiv:2603.02859`, all 16 pp.); Eberl 2022 (`arXiv:2208.13732`, all 16 pp.); Parikh 1971
    §§1–4 text; Sazonov 1995 §§3–4 (author text lines 350–800); Pudlák 1998 §§3.2–4.2; Dragalin 1985 pp. 58–59; Orevkov
    1990 pp. 242–243 (Theorem 1); all notes in `sources/`. (Mycielski 1981/1986 JSTOR PDFs were paywalled and read via
    published abstracts + Eberl 2022 §§1.2, 3.2.)
  - *Grok ([`reviews/grok-sazonov-1995.md`](reviews/grok-sazonov-1995.md)):* Sazonov 1995 full author text + checked
    Python `FEAS` / cut-free `LK` kernel ([`reviews/sazonov/`](reviews/sazonov/)).
  - *Kimi ([`reviews/kimi-q2-q8.md`](reviews/kimi-q2-q8.md)):* `Q2a` upper-bound optimizations (finding the `19`-line
    `L_2` cut crossing `2n + 4` at `n = 8` without claiming unrestricted global minimality) and `Q8a`–`Q8b` conformance
    constructions.

---

## Active Wave-2 targets

1. **Many-series partial-term & arrow-graded checker (`MSPT`, `CALCULUS.md` §§2–3).** Implement `MSPT` (`E_S(t)` guards,
   cross-series `exp : K → N`, 1981 `wdc` semi-closed ranges), identify the exact first failing line of the 124-line
   Solovay refutation (and test the adversarial `N`-quantified bypass to see why graded successor + non-total coercion
   are both needed), and measure what ordinary bounded arithmetic costs in `MSPT`.
2. **Finite-stage soundness & completeness in Lean 4 (`lean/`).** Mechanise soundness and finite-stage completeness of
   the partial-term / graded calculus alongside Grok's pinned 14-axiom `FEAS_0` + Sazonov's Metatheorem and Astra's
   repaired `W_R(k)` Parikh bound in zero-Mathlib Lean 4.36.0, with `#tooth` mutation checks.
3. **Occurrence-based apparent-contradiction checker (`CALCULUS.md` §4).** Remove hash-consing from the trusted path,
   implement arrival-ordered componentwise `id(o_1, o_2)` and literal 1961 p. 211 `F_p, G_p, H_p` arrow products, and
   compute whether the 124-line and tower contradictions are real or apparent under explicit collation budgets.
4. **Positive `ZF⁻` derivations in `D_l` + `wdc` (`ZF.md`).** Push concrete `ZF⁻` proofs (Kuratowski pair projections
   and finiteness of the union of two explicit finite sets, `1961` pp. 201–202) through a `D_l` and arrow-range checker
   built from clauses A–L, computing explicit finite models and characterizing the maximal verified fragment.
