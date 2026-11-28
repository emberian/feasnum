# HORSESHIT

What is broken, circular, or misframed—first in the scoreboard we inherited and used in Wave 1, and second in the
primary papers themselves—with exact attribution for each finding.

---

## 1. The scoreboard bias of Wave 1: measuring Esenin-Volpin against `T_1[θ]`

`DESIGNS.md` evaluates every design against a single object: Parikh's one-sorted classical theory `T_1[θ]` over `{0, S,
+, 2^x}`, with `2^x` as a total function symbol, `SuccExp0`, `ExpStep`, `ZeroAdd`, `ExpCong` as 1-line unit-cost axioms,
and `O(1)` hash-consed formula identity (`ExprId == ExprId`).

Measuring Esenin-Volpin's programme against `T_1[θ]` and then complaining that each design "puts feasibility in by hand"
gets the causality backwards:

1. **Esenin-Volpin explicitly rejects `T_1[θ]`'s premises on p. 202 of his 1961 paper (read from scan).** He rejects
   (a) categoricity of a single natural series, (b) everywhere-defined `a + b, a · b, a^b` on a concrete natural series
   (analysing Landau on p. 204: superposing `λn(n + b)` into a total binary `+` on a short series begs the question;
   `+, ·, a^b` are **partial**), (c) mathematical induction, and (d) external detachment without explicit occurrence
   identification. Every short **exponential** refutation in `kernel/` (`refute_cuts`, `refute_ferrante_rackoff`,
   `refute_solovay_graph`) works only because `y + 2^x` is granted as a total term inside the same series and `ExpStep`
   is free (whereas unary-numeral compressions like the 19-line `S^8 0` witness and Boolos's chain rely on higher-order /
   iterated universal instantiation and still write `S^n 0` at the root). Observing that
   1981's `wdc` condition holds on `refute_cuts` once binary `+` and `2^x` are added back as primitive constructors is
   not catching Esenin-Volpin "smuggling feasibility in"—it is confirming that his `wdc` condition relies on his stated
   premise (b) (`f(φ(u)) ≤ f(u) + 1`, `1981` p. 287).
2. **Hash-consing erases his central technical restriction.** `Arena` interns structurally equal formulas to the same
   `ExprId`, making identity free and instantaneous. From 1961 (p. 212) through 1981 (p. 277) and 1995 (p. 31),
   Esenin-Volpin's core claim is that expressions are concrete occurrences (*formuloids* / *termoids*), two composite
   occurrences can be identified only *after* both have arrived and their parts have been identified, and a pair `A` and
   `¬A` whose occurrences cannot be identified within budget is only an *apparent contradiction* (*contradictoid*). A
   side counter (`collate`) that never gates inference does not test that claim; the occurrence-based checker specified
   in [`CALCULUS.md`](CALCULUS.md) §4 does.
3. **Losing closure under external detachment and non-formulability in `PRA` are features of the target semantics, not
   gotchas.** Kreisel's failure (ii) (`⊢_[N] A` and `⊢_[N] A → B` without `⊢_[N] B`) is an expected property of any
   resource-indexed consequence relation (including finite pseudo-models, Design 5), and Esenin-Volpin states explicitly
   (`1981` pp. 274–275, read from scan) that finiteness in his ontological sense is not expressed by a traditional
   formula and so does not take the form of a `PRA` sentence subject to Gödel II. The real question—posed positively in
   [`CALCULUS.md`](CALCULUS.md)—is: **in the many-series partial-term and collation logic where the 124-line proof is
   rejected for a principled semantic reason, how much ordinary mathematics goes through and at what cost?**

---

## 2. Four genuine defects in Parikh 1971 §2 as printed

Primary-scan inspection of Parikh 1971 pp. 498–502 (Gemini on pp. 498–501; **GPT-6.2 Astra** on pp. 499–502 in
[`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md)) established four distinct bugs in Theorem 2.2a/2.2b:

1. **`k = 0` edge case:** `n · e*(0, 0) = 0` in 2.2a (and `e*(2, 0) = 2` independent of `n` in 2.2b), refuted by
   `refute_direct(3)` (`n = 3, k = 0, r = 0`). Fix: replace `½k(k+1)` at `k = 0` by `1`.
2. **Off-by-one rank in Definition 2.3 (`k > 0, r_0 = 0`):** Definition 2.3 defines `r(P)` as the maximum number of
   quantifiers strictly inside `A` across `F`-axioms `A(t) → ∃x A(x)`, omitting the bound `∃x`. When `A` is
   quantifier-free, `r_0 = 0`, yet `ε_x A(x)` has Hilbert–Bernays rank `1`. `refute_boolos_chain` in
   [`artifact/feas.py`](artifact/feas.py) refutes `T_1[S^1024 0]` in tree form with `n = 1, k = 21, r_0 = 0`
   (`231 < 1024`); **GPT-6.2 Astra** ([`reviews/astra_parikh_check.py`](reviews/astra_parikh_check.py)) gives a `2^7`
   addition/power variant refuting the printed bound already at `128 > H(15) = 120`.
3. **Sylvester branch copying on p. 501 and double-exponential growth at actual rank `R = 1`:** Eliminating `e_1` (`b_1`
   critical formulas) inflates `e_2`'s critical formulas to `(b_1 + 1)b_2`, so surviving marked leaf copies follow
   `D_0 = 1, D_i = D_{i-1}(1 + b_i D_{i-1})`: at `b_1 = … = b_b = 1`, `D_b = 2, 6, 42, 1806, 3263442` (Sylvester's
   sequence minus `1`), exceeding Parikh's `2^H(4) = 1024` at `b = 4`. **GPT-6.2 Astra**
   ([`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md) §§3–4) proves:
   - `W_1(k) = D_k`, `W_{j+1}(k) = max_{1 ≤ b ≤ k} D_b · W_j((k - b)D_b)` (bounded above by a tower of height `2R`) is
     a **valid sufficient upper bound** for `R` occupied Hilbert–Bernays critical ranks;
   - at **actual** critical `ε`-rank `R = 1`, spending uncharged propositional width on a quantifier-free first-drop
     partition (`0 ≤ j < 2^(2^20)`) yields a tree refutation (prose mathematical proof in §4, not yet entered as a
     `kernel/` object) with `n = 1, k ≤ 102, R = 1` where `M = 2^(2^20) > 2^H(102)`, refuting the single-exponential
     `2^H(k)` bound for actual rank `R = 1`;
   - **open:** because that construction's source matrix `C(b)` contains two inner quantifiers (`1 + max #Q(A) = 3`),
     it does *not* refute a single-tower bound indexed by the larger syntactic number `r = 1 + max #Q(A)`.
4. **Missing `0, 1` in Theorem 2.2b (p. 501):** `A_j = [2^(2^j), 2^(2^(j+1)))` omits `0` and `1`, so interpreting `F(x)`
   as `∃j < i (x ∈ A_j)` falsifies `F(0)`; replacing it by the initial segment `x < 2^(2^i)` (`0 ≤ i ≤ N`) repairs it.

---

## 3. Unpriced `Π_1` helper equations and non-polynomial conservation (`Q3e`)

In Parikh's `T_1[θ]`, true universal equations of `PA⁺` and the external numerical promise `val(θ) = m` carry unit proof
cost. **GPT-6.2 Astra** ([`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md) §7, prose proof) shows that
diagonalising a bounded `PA⁺` proof-search indicator `g(ē_0, j̄)` produces closed primitive recursive terms `θ_j` of
standard value `1` for which `T_1[θ_j] ⊢ θ_j ≠ 0` in `O(j)` symbols with `n = k = R = 0`, while every `F`-free `PA⁺`
proof of `θ_j ≠ 0` exceeds `2^j` symbols. Uniform polynomial-size conservation in `|P|` fails unless the ambient proof
certifying `θ`'s value is priced too.

---

## 4. Exact obligations left open in Esenin-Volpin's 1961–1981 `ZF` texts

From **GPT-6.2 Astra**'s full scan reading and transcription of 1961 pp. 201–223 and 1970/1981 checks
([`reviews/astra-zf-1961-1981.md`](reviews/astra-zf-1961-1981.md), [`reviews/zf_finite_checks.py`](reviews/zf_finite_checks.py))
together with our direct scan reading of 1961 pp. 202–212 and 1981 pp. 274–283:

1. **1961 stroke bound vs. 1970 estimate (`Q6d`):** Under the printed 1961 p. 211 Condition II product `F_p = F_p* ∪ G_p
   ∪ H_p`, `l` unary `0/1`-stroke arrow occurrences attain at most **`2^l - 1` strokes** (`1, 3, 7, 15, 31`), whereas
   1970 p. 36 prints the loose upper bound `2^(2^l)` without derivation.
2. **Fixed finite cutoff vs. graded ranges (`Q6e`, `Q6a`):** On a single fixed finite universe `U = K_j ⊔ D_ρ`, Union
   and all Separation instances hold, while global Pair, Power Set, nondegenerate Replacement, and Infinity fail at the
   top layer (`zf_finite_checks.py`). Moving to 1981's arrow-weighted variable ranges `rg x̄ = {f ≤ m + w(x̄)}` (`wdc`,
   pp. 280–288) validates Pair, Union, bounded Power Set, Separation, and witnessed overset Replacement in concrete
   finite models!
3. **The two genuinely unclosed obligations in 1981:** (i) full Replacement over arbitrary unrelativized formulas is
   explicitly deferred on p. 289 to the unpublished 1969 VINITI deposit `[4]`, and (ii) the range-extension postulate
   `(Ext): ∀x^b B ⊃ ∀x^c B` (`b < c`, p. 302)—needed when lifting a theorem proved on a smaller range to a larger one
   without uniformly shifting all witness grades via `SP1/SP2` (pp. 306–307)—fails unrestrictedly at the boundary (e.g.
   `∀x (x ≠ 2)` or `∀x ∃y^2 (y = Sx)` from `{0,1}` to `{0,1,2}`, cf. p. 306 and [`ZF.md`](ZF.md)), and the mutual
   compatibility of Carnap r.s.t. extensions proposed to govern it is left uncertified on p. 305.

---

## 5. Self-corrections to earlier commits in this repository

1. **Removed unproved minimality claims (`5a`):** Earlier text in `derivations.rs` and `README.md` referred to a
   nonexistent `search.rs` and called `2n + 4` minimal below `n = 8`. As **Kimi** noted
   ([`reviews/kimi-q2-q8.md`](reviews/kimi-q2-q8.md)), `19` lines at `S^8 0` is an explicit upper bound strictly beating
   `20`, while unrestricted line-bounded search without a symbol/skeleton bound is infinite. `Suite D` now uses globally
   minimal `1`-line axiom thresholds.
2. **Renamed `clos0` → `norm0` (`5b`):** `kernel.rs` computed ground `Step0` instances via a call-by-name detour
   normaliser, which tautologically agreed with normal form; literal 1961 p. 211 `F_p, G_p, H_p` arrow-product closure
   and 1981 p. 280 compositional closure belong in the occurrence-based checker (`CALCULUS.md` §4).
3. **Distinguished `kernel/` derivations from prose proofs (`5c`, `5f`):** Suite B in `kernel/` checks the classical
   `BotC` Ferrante–Rackoff and Solovay truth-value-graph derivations; the minimal-logic `¬¬`-translation, the rank-1
   `2^(2^20)` construction, and the `Q3e` diagonal proof are prose proofs by **GPT-6.2 Astra** in
   [`reviews/astra-parikh-1971.md`](reviews/astra-parikh-1971.md).

---

## 6. Wave-two claims that exceeded the artifacts

Found by two read-only audits ([Devin](reviews/devin-wave2-audit.md), [Grok](reviews/grok-wave2-audit.md)) and
corrected in place in wave three.

1. **"`RangeAudit.lean` verifies the closed-term escape."** The lemma `groundEscape` was
   `(∀ n ≤ 0, n = 0) ∧ 1 ≤ 1 ∧ 1 ≠ 0`. The file is deleted. The escape is now excluded by the instantiation rule of
   `lean/Feasnum/Graded.lean`, whose second premise is a derivation that the term lies in the binder's range.
2. **"Constructive diagram completeness."** `lpt_completeness` covered closed quantifier-free sequents. It is replaced
   by `stage_complete` for the full language, which is still the textbook completeness of a diagram with domain
   closure, one stage at a time; and `hasLast_*` shows nothing stronger against finite stages is available.
3. **"Finite consistency of the `T_1` analogue"** had `¬F(θ)` among its axioms. Now no axiom says `K` is short;
   `reaches_iff` and `reach_needs_laws` give the bound from the number of successor axioms a proof uses.
4. **"Δ₀ cuts leave Sazonov's `2^1024` threshold intact"** (`reviews/grok-sazonov-1995.md` §7). False. Bounds
   mentioning earlier eigenvariables bring the largest term to 1,026 leaves, and one cut with a closed bound to
   `2^512`.
5. **"Exact global minimum of shortest refutations", "`FNP1` byte minima".** The minima are for a six-rule
   implication/universal calculus, by trusted code; the byte figures are minima of the canonical encoder only (a
   12-byte refutation of `T_1[0]` is accepted by the verifier).
6. **"Enumeration of the union of two arbitrary finite sets."** One fixed example, `{a1,a2} ∪ {b1,b2}`.
7. **"`parikh_22a/b` mechanise repaired Theorem 2.2", "every normal natural deduction".** The Parikh theorems take
   an elimination trace as hypothesis; the Sazonov theorem is for cut-free one-sided LK.
8. **Section 4 item 3 above** named unrelativised Replacement and `(Ext)` as "the two genuinely unclosed
   obligations". There is a third and earlier one: read literally, the 1961 system has identity-Replacement, which
   Scott's theorem places inside Zermelo set theory. See [`ZF.md`](ZF.md), "Where the transfer breaks".
