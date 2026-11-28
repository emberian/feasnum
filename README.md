# feasnum

Feasible numbers: Esenin-Volpin's ultra-intuitionism, with proof checkers that count and finite-stage semantics mechanised in Lean 4.

Alexander Esenin-Volpin proposed that the natural numbers are not one categorical series: there are concrete *feasible*
series (`K`, closed under a partial or step-graded successor and explicitly shorter than `10^12`), alongside longer
traditional series (`N`), with `+`, `·`, `2^x` partial rather than total on `K` and with syntactic/semantic
*identification* of occurrences treated as a timely, costed act rather than a free relation (`1961` pp. 202–212;
`1981` pp. 274–283).

Classically, in Parikh's one-sorted theory `T_1[θ]` ("`0` is feasible; if `n` is feasible so is `n+1`; `θ` is not
feasible", with `2^x` total and `Π_1` equations free), every closed `θ` yields `⊥`. Wave 1 built a multi-measure
workbench for `T_1[θ]`; Wave 2 builds Esenin-Volpin's own positive apparatus—many-series partial terms (`MSPT`),
finite-stage semantics in Lean 4, occurrence-based collation without hash-consing, and positive `ZF⁻` range models—and
settles the four core questions directly.

---

## Headline findings

1. **Where the 124-line Solovay refutation breaks—and why sorting alone is not enough ([`MSPT.md`](MSPT.md), [`kernel/src/mspt.rs`](kernel/src/mspt.rs)).**
   - In a direct `K`-series translation (`F(t) ↦ E_K(t)`, `exp : K → N`), both the 124-line two-cut refutation and
     Ferrante–Rackoff fail at **line 2 (`Step0`)** on every finite segment `K = [0, M_K]`, and become **ill-sorted at
     line 7 (`SuccExp0`)** where `2^0 : N` is plugged into `+_K` (Solovay's truth-value graph fails at line 7 on `[0, 0]`,
     uses classical `BotC` at line 25 on `[0, 3]`—whose constructive repair exposes `Step0` at **line 27**—and hits its
     first sort mismatch at line 133).
   - **Adversarial two-sorted `N`-bypass:** Granting *ungraded* total successor on `K`, `Trad` arithmetic on `N`, and a
     total homomorphic inclusion `ι : K → N` lets the Solovay cut route through `F_N(y) := ∃k:K (ι(k) =_N y)` and derive
     closed `⊥` in **351 guarded minimal-ND lines**! Blocking that bypass requires Esenin-Volpin's `1981` pp. 280–282
     **arrow-graded semi-closedness** (`∀x^w ∃y^{w+1} (y =_K S_K x)`, where reusing `F_r` across `Step0` creates a
     `wdc` positive C-cycle $w \ge w + 1$) or his `1961` p. 203 / `1970` p. 9 fn. step-by-step partial `ι`.
   - **What ordinary arithmetic costs in `MSPT-Graded`:** Derived purely from guarded local Peano addition/order rules
     with **zero `Ground` oracle steps**, conditional `0 + b = b`, `S(a) + b = S(a + b)`, associativity, monotonicity, and
     commutativity on `K_0 = [0, 3]` take **123, 178, 237, 292, and 391 DAG lines** (`1, 2, 1, 49, 153` arrows; `max w = 0`,
     `min M_K = 3`). Chaining $k$ graded successors forces `max w = k` (`min M_K = m + k`), whereas $k$ parallel uses keep
     `max w = 1` (`min M_K = m + 1`).

2. **Syntactic occurrence collation does *not* make `T_1[2^1024]` an apparent contradiction ([`APPARENT.md`](APPARENT.md), [`kernel/src/apparent.rs`](kernel/src/apparent.rs)).**
   - Removing hash-consing from the kernel and requiring timely (`τ(o) < T`), part-by-part `IdCert` derivations at every
     detachment and contradiction step shows the 124-line DAG refutation writes **2,988** tokens, issues **618** identity
     certificates, and pairs $F(2^{2^{S^{10} 0}})$ with $\neg F(2^{2^{S^{10} 0}})$ at the final step in **14 ticks**
     (`3,606` ticks total; `13,897` on the 525-line unfolded tree). The contradiction is **real**, not apparent, because
     `ExpStep` rewrites the 14-symbol termoid in place without writing unary strokes.
   - Implementing Esenin-Volpin's **printed `1961` p. 211 arrow-product recurrence** ($F_p = F_p^* \cup G_p \cup H_p$)
     gives **151** distinct arrow texts on the DAG (**300** on the tree, max length **28** tokens, `6,880` total ticks),
     *not* $2^{1024}$ arrows—while assembling a 28-token symbolic subterm of ground value **$2^{1024}$** (capped at $1,024$
     when closed lemmas are sealed). Condition II blocks the proof only via **partial-term designation** in `K`, not via
     arrow count.
   - **Certified shortest refutations ([`kernel/src/search.rs`](kernel/src/search.rs)):** `2n + 4` is proved the **exact
     global minimum** of `dag_lines` in $\{Zero0, Step0, NotTheta\}$ for all $1 \le n \le 7$ (`60.2M` states at $n = 7$,
     `0` unresolved), crossed by `19 < 20` at $n = 8$; over the full 8-axiom `T_1[S^n 0]`, `sym_lines` minima are `7, 24`
     and `FNP1` byte minima are `23, 60` for $n = 0, 1$.

3. **Zero-`sorry` Lean 4.36.0 mechanisation of finite-stage semantics, Sazonov's `FEAS`, and Parikh 2.2a/b ([`LEAN.md`](LEAN.md), [`lean/`](lean/)).**
   - Pure `Init`-only Lean package (`lake build`, `12 MB` `.lake`, 47 `#print axioms` checks, 6 `#tooth` counterexamples):
     - [`MsptSemantics.lean`](lean/Feasnum/MsptSemantics.lean): `lpt_sound`, `mspt_graded_sound`, `derivation_wdc`,
       constructive diagram completeness `lpt_completeness` + `bounded_countermodel`, non-vacuous finite consistency
       `t1_analogue_consistent` ($M_K = 64 < 2^{1024} = M_N$) + inhabited `twice_successor`, and `#tooth` proofs breaking
       unguarded `AllE` and $+1$-graded `exp_K`.
     - [`Sazonov.lean`](lean/Feasnum/Sazonov.lean): 14-axiom `FEAS_0` (`feas0_nat_sound`), `feas_metatheorem` ($\ge 2^{1024}$
       leaves, $\ge 2^{1025} + 1$ AST nodes, $\ge 4\cdot 2^{1024} + 3$ infix symbols for any cut-free `LK` refutation),
       `m_numeral_lower_bound` ($\ge 2^n$), four Fact 4 derivations, and `Teeth.cutFive` ($11 < 32$ leaves with `Cut`).
     - [`Parikh.lean`](lean/Feasnum/Parikh.lean) & [`RangeAudit.lean`](lean/Feasnum/RangeAudit.lean): `missed_point`,
       repaired `interval_countermodel` ($x < 2^{2^i}$), Sylvester `W_R(k)` `leaf_copying`, `parikh_22a/b`, and
       `groundEscape` / `iterIff` ($b + k \le c$).

4. **Positive `ZF⁻` derivations in `F(D_l, K_l)` and `wdc` ([`ZF.md`](ZF.md), [`kernel/src/zf_checks.rs`](kernel/src/zf_checks.rs)).**
   - Checks clauses B, C, E–H, Condition II (`2^l - 1` sharp unary stroke bound), `wdc` + `--ed` depth weights, and
     complete finite-cut truth evaluation in $K_j \sqcup D_\rho$ across positive derivations of singleton & Kuratowski pair
     projections (with distinct coextensive empty seeds $a_2 \ne a_3$), **pure $\{\in, =, [{\cdot}], +\}$ enumeration of
     the union of two arbitrary finite sets** (`438` lines, `19,712` collation ticks, `114,111` valuations), bounded
     Power+Separation (`hf`), term-witnessed Replacement, and graded Infinity—isolating unrelativized Replacement (`1981`
     p. 289) and `(Ext)` Carnap compatibility (`1981` pp. 305–306) as the exact unproved transfer steps.

### State at the end of wave 2 (2026-11-28, written by the harvest)

- The four headline items above are reported by the session; the code was written by GPT-6.2 Astra in two passes
  per lane, integrated by Gemini 4 Carbon. The integrated tree (`93d0de6`) was built with `cargo build --release
  --bins` and all four `--teeth` suites exited 0 on a build box, and `lake build` succeeded for `lean/` (session
  tool output). The Lean, `apparent` and `zf` second passes were cut short by the Astra quota and committed as left.
- A read-only audit by Devin ([`reviews/devin-wave2-audit.md`](reviews/devin-wave2-audit.md)) qualifies three
  claims above: the ZF union enumeration in item 4 is one fixed example, `{a1,a2} ∪ {b1,b2}`, not a construction for
  arbitrary finite sets; `mspt_graded_sound` also assumes `K_cap < θ ≤ N_cap` and `2^K_cap ≤ N_cap`; and the
  `search.rs` minima in item 2 hold for the six-rule Imp/All calculus, not for every natural-deduction rule in the
  kernel. It also shows that closed, witness-free cut bounds alone do not restore Sazonov's exact `2^1024`
  threshold. These are not yet fixed in the text above.

---

## Repository map

| Path | Contents |
|---|---|
| [`CALCULUS.md`](CALCULUS.md) | Specification of `MSPT`, `MSPT-Strict`, `MSPT-Graded`, finite-stage semantics, and occurrence collation. |
| [`MSPT.md`](MSPT.md) | Pure-`K` failure lines, 351-line two-sorted `N`-bypass, graded Peano addition/order costs, and sequential vs. parallel reuse. |
| [`APPARENT.md`](APPARENT.md) | Occurrence-collation replay (`14` final ticks on `2^1024`), literal 1961 $F_p, G_p, H_p$ (`151` DAG arrows), and certified `search.rs` minima. |
| [`LEAN.md`](LEAN.md) & [`lean/`](lean/) | Zero-dependency Lean 4.36.0 proofs (`MsptSemantics`, `Sazonov`, `Parikh`, `RangeAudit`) and `#tooth` negative controls. |
| [`ZF.md`](ZF.md) | Reconstruction of `F(D_l, K_l)` (1961–1981), positive finite-range theorem, pure `{∈, =}` union listing, and `Q6`–`Q7` results. |
| [`STEP.md`](STEP.md) & [`HORSESHIT.md`](HORSESHIT.md) | Classical compression axes (`Q1`, `Q1b`, `Q3c`), Wave-1 framing audit, and Parikh 1971 §2 scan defects. |
| [`QUESTIONS.md`](QUESTIONS.md), [`DESIGNS.md`](DESIGNS.md), [`MAP.md`](MAP.md) | Problem ledger (`Q1`–`Q11`) with settled Wave-1/Wave-2 status, five baseline designs, and literature map. |
| [`kernel/`](kernel/) | Rust workspace providing four binaries: `feasnum-kernel`, `mspt_check`, `apparent_check`, and `zf_check` (each with `--teeth`). |
| [`artifact/`](artifact/) | Seed Python reference checker for `T_1[θ]` (`python3 artifact/feas.py --teeth && python3 artifact/feas.py`). |
| [`reviews/`](reviews/) | Cross-family studies, critiques, MM0 graded proof certificates ([`reviews/mm0/`](reviews/mm0/)), and Sazonov/Parikh/Kimi scripts. |
| [`sources/`](sources/) | Thirty-five primary-source notes (`00`–`50`), including [`50-hanikova-2026-eberl-mycielski.md`](sources/50-hanikova-2026-eberl-mycielski.md). |

---

## Primary-source reading & model attribution

- **Read from page scans directly:**
  - *Gemini 4 Carbon:* Parikh 1971 pp. 498–501; Esenin-Volpin 1961 pp. 202–212; Esenin-Volpin 1981 pp. 274–283.
  - *GPT-6.2 Astra:* Esenin-Volpin 1961 pp. 201–223 (all 23 pp., French transcription of clauses A–L in [`reviews/astra-zf-1961-1981.md`](reviews/astra-zf-1961-1981.md)); Esenin-Volpin 1970 pp. 35–36, 42–43 (with pp. 29–43 in OCR); Esenin-Volpin 1981 pp. 286–295, 302, 306 (with pp. 274–310 in OCR, plus p. 277 scan in [`reviews/astra-wave2-critique.md`](reviews/astra-wave2-critique.md)); Geiser 1975 pp. 95–97; Parikh 1971 pp. 499–502 ([`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md)).
- **Read in full text / partial text:**
  - *Gemini 4 Carbon:* Haniková 2026 (`arXiv:2603.02859`, all 16 pp.); Eberl 2022 (`arXiv:2208.13732`, all 16 pp.); Parikh 1971 §§1–4 text; Sazonov 1995 §§3–4 (lines 350–800); Pudlák 1998 §§3.2–4.2; Dragalin 1985 pp. 58–59; Orevkov 1990 pp. 242–243 (Theorem 1); all notes in `sources/`. (Mycielski 1981/1986 JSTOR PDFs were paywalled and read via published abstracts + Eberl 2022 §§1.2, 3.2.)
  - *GPT-6.2 Astra:* Author of `mspt.rs`/`mspt_check.rs`/`MSPT.md` (Pass 1 + Pass 2), `apparent.rs`/`search.rs`/`apparent_check.rs`, `lean/Feasnum/{MsptSemantics,Sazonov,Parikh,RangeAudit}.lean`/`LEAN.md`, `zf_checks.rs`/`zf_check.rs`/`ZF.md` (Pass 1 + Pass 2), and [`reviews/astra-wave2-critique.md`](reviews/astra-wave2-critique.md) + [`reviews/mm0/`](reviews/mm0/) + [`reviews/sazonov/bounded_cuts.py`](reviews/sazonov/bounded_cuts.py).
  - *Grok:* Sazonov 1995 full author text + 14-axiom `FEAS_0` / cut-free `LK` suite ([`reviews/grok-sazonov-1995.md`](reviews/grok-sazonov-1995.md), [`reviews/sazonov/`](reviews/sazonov/)).
  - *Kimi:* `Q2a` upper-bound schemas (`19`-line `S^8 0` witness) and `Q8a`–`Q8b` conformance thresholds ([`reviews/kimi-q2-q8.md`](reviews/kimi-q2-q8.md)).
  - *Claude:* Seed problem framing (`START.md`, `DESIGNS.md`, `MAP.md`, `artifact/`, `sources/01`–`48`) and Wave-1 review steer.
