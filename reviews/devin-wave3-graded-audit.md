# Adversarial audit: `lean/Feasnum/Graded.lean` vs CALCULUS.md §§2–3, LEAN.md

Read-only audit. Sources consulted: Graded.lean (all 1216 lines), CALCULUS.md,
LEAN.md, sources/51, sources/52, Yessenin-Volpin 1981 pp. 274–295 and 302–308,
Ésénine-Volpine 1961 pp. 202–209.

## Findings

### 1. `reaches n` is underivable in the bare graded theory — `iota` has no rules
`Graded.lean:43,697` (`reaches n := .ex (full .K) (.eq (.iota (.var .here)) (.num n))`).

`D` (lines 264–304) contains **no rule that produces `mem` or `eq` on an `iota`
term**, and no rule that computes `expKN`/`expN`. The only `eq`-producing rules
are `refl`, `numSucc`, `numAdd`, `substEq` (which needs an existing `eq`) and
`law`/`hyp`. Since `iota` never appears inside a derivable `mem` or `eq`, the
formula `eq (iota t)(num n)` for a closed `t` can only enter a derivation as a
`law` or `hyp`. Consequences:

- In `T1 m ok` alone — and in `Plus (T1 …) X` for any `X` that does not contain
  iota-equations — `reaches n` is underivable for *every* `n`. So
  `feasibility_lower_bound` (line 824) is vacuous for every such `X`: its
  content is carried entirely by the choice of `X`.
- The theorem is not vacuous for `X = TradTruths`, but only because TradTruths
  happens to contain the *guarded* implication
  `mem (full K)(num n) → eq (iota (num n))(num n)` — true in every stage with
  `cap N = none` (when `n ≤ cap K`, both sides eval to `n`). Each use costs one
  `law` leaf, so a real proof of `reaches n` needs `n−m` step leaves **plus at
  least one Trad leaf**. The unguarded equation `ι(n̄) = n̄` is **not** in
  TradTruths (it fails in any stage with `cap K < n`), so the doc's "a total
  inclusion ι" understates what the proof actually consumes.
- Note the asymmetry: `memMul` would be *unsound* here (a product `x·0 ∈ (K,w)`
  does not imply `x ∈ (K,w)` when `rng w < x ≤ cap`); its absence is correct
  design. But the missing `memIota` (`iota t ∈ full N → t ∈ full K`) and
  `numIota` (`mem (full N)(iota (num n)) → eq (iota (num n))(num n)`) are
  *sound*, expected, and absent — their absence is exactly what makes `reaches`
  need a semantic axiom.

### 2. `TradTruths` is not "Esenin-Volpin's Trad"
`Graded.lean:1047–1057`; CALCULUS.md §3 "Lower bound" (line ~113).

1961 p. 205 defines the postulate Trad as: a series `N` exists in which `2^a` is
everywhere defined and can be iterated any number of times *of N*. That is a
single closure postulate. `TradTruths a` is instead *every formula, about `K`
as well as `N`, that holds in all stages with `cap N = none` and all N-grades
unbounded* — e.g. it contains guarded facts about `K` such as
`mem (K 5)(num 3) → mem (full K)(num 2)` and the cross-sort iota implication of
finding 1. The parenthetical "(…: Esenin-Volpin's Trad)" overstates the
correspondence: this is the semantic truth-set of the unbounded-N stages, not
the cited postulate. (The extra strength cannot shorten `reaches` proofs — all
members are valid in `stageOf` — so the bound is unaffected; the defect is
attribution.)

### 3. The bound fails under an extension every principle of which is 1981-admissible
`reach_needs_laws` (lines 1063–1070), `doubling_upper_bound` (850).

Strongest natural extension breaking `n ≤ m + d.laws` and `n ≤ (m+1)·2^d.laws`:

```
inductive ExpStep (ok : Nat → Prop) : Theory
  | exp (h : ok w) : ExpStep ok
      (.all (K w) (.ex (K (w+1)) (.eq (.iota (.var .here)) (.expKN (.var (.there .here))))))
```

— graded exponentiation into `K` at unit grade cost, expressible thanks to
`iota`. It is valid in `stageOf r G` whenever `2^(r i) ≤ r(i+1)` (take
`r 0 = m`, `r(i+1) = 2^(r i)`): each axiom leaf buys one level of a tower, so
`reaches` of `~2↑↑k` is derivable with `O(k)` axiom leaves (the step's witness
`z'` gives `eq (iota z')(expKN x)`; a Trad leaf for the guarded
`expKN`-numeral equation converts it to `reaches`). Both the linear and the
exponential bounds fail by an arbitrary factor.

Every added principle is one Esenin-Volpin accepts in the cited pages: 1981
p. 293 explicitly admits "any finite list of symbols for primitive recursive
functions" into the language and redefines the ranges as `φ`-fold iterations of
a strictly monotone majorant `φ(e) > e`; the axiom is precisely the
function-application arrow `x̄ → φ(ȳ)` graded one step. The same holds for a
graded `mul` axiom (`r(i+1) ≥ r(i)²`). This does not falsify the *theorems as
stated* (they quantify only over `T1`/`AddStep`), and CALCULUS.md concedes the
point qualitatively in §3 "What the bound depends on" and §3.1 "not vindicated"
item 4 — but it shows the bound is a statement about the *syntactic budget
menu*, not about proof length in general.

### 4. "Model of size `m + |G|`" is loose prose
CALCULUS.md §3 (lines ~115, ~176); `stageOf` at `Graded.lean:733`.

In the model used for `feasibility_lower_bound`, `cap K = m+|G|` so the K-sort
has `m+|G|+1` elements, and `cap N = none` so **N is all of ℕ** — the model is
infinite. "Model of size m+|G|" is wrong twice (off-by-one, and only K is
finite). The intended reading (K-length `m+|G|`) is fine.

### 5. "Range of grade `w` = `φ^w(m)`" is not what `stageOf` computes
CALCULUS.md §3 line ~129; `Graded.lean:733–735`.

`rng K w = r(below G w)` — the number of *permitted* grades strictly below `w`,
not `w` itself. For a sparse `G` (e.g. `G = [7]`), grade 7 has range `r(1)` and
all other grades collapse to `r(0)`. The 1981 definition it cites does use the
weight as iteration count; the identification `grade w = φ^w(m)` holds only for
contiguous `G = range k`. Also: `below` counts *with multiplicity*, so
`G = [w,w]` buys range `r(2)` from one distinct axiom — the bound is per
axiom-leaf-use, not per distinct grade, which the prose elsewhere states
correctly but this sentence does not.

### 6. `carnap`, `memSucc`, `memAdd`, `memNum` are sound only under the initial-segment stipulation
`Graded.lean:284–304`.

Answer to Q2's first half: every rule was checked against an independently
written stage semantics and is sound — but `carnap` is sound *only because*
ranges are stipulated downward closed: `¬(N+1 ∈ b)` + initial-segmentness is
what excludes every `v > N`. If a stage allowed a range `{0..a} ∪ {b}` with
`b > N+1`, `carnap` would conclude `∀x^b A` from premises that all hold while
`A(b)` fails. The same stipulation is what makes `memAdd` and `memNum` sound.
This is a deliberate semantic choice (matching E-V's requirement that ranges
contain everything that arrives earlier, 1981 p. 279) — flagging it as the
load-bearing peculiarity, not as a bug.

### 7. No `0 ∈ b` rule; no numeral membership in `N` at all
`Graded.lean:264–304`.

Ranges are initial segments, so `0 ∈ b` holds in *every* stage, yet no rule
derives `mem b (num 0)` — it is reachable only via the base axiom (then
`memNum`/`memUp`), via `TradTruths` (where it is a law), or via a `Diagram`.
Likewise `mem (full N)(num n)` is underivable in `T1` for every `n` (no
computation rules for `expKN`/`iota`, no `memIota`). E-V does assume ranges
contain their "initial events" (1981 pp. 281–282); a `memZero` rule is the
expected base case and its absence is a small expressivity gap.

### 8. CALCULUS.md §3.1, item 3: misstates the content of 1961 p. 206
CALCULUS.md lines ~142–143.

The doc: "'a model in which all theorems whose proofs have length ≤ l₀ are
true' exists for the arithmetic of one short series, with model size computed
from the proof." What p. 206 actually does: for an *arbitrary* (possibly
inconsistent) formal system `S` with a contradiction of length `l`, set
`ζ = 2^{l+k}` (`k ≤ 50`), and seek a model — the ramified process `D_γ` with
series `K_ζ` — in which all theorems of `S` with proof length `< l` are true.
It is the consistency vehicle for `ZF`/`ZF'`, not "the arithmetic of one short
series". The shape claimed (bound computed from the proof length) is right;
the domain is wrong.

### 9. CALCULUS.md §3.1, item 4: wrong causal attribution
CALCULUS.md lines ~144–145.

"the closed-term bound of pp. 287–288 is needed; both are consequences of the
membership premise." The 1981 closed-term requirement (constants of `De` must
lie in the range of every variable) corresponds to `memNum`/`memSucc` — which
follow from ranges being *initial segments* (a semantic stipulation in
`Stage`/`InRange`), not from `allE`'s membership premise. The `E(t)`-premise
countermodel (`closed_term_escape`) shows the membership premise is needed for
*soundness*; the closed-term floor would exist in the calculus with either
premise. Mild conflation.

### 10. CALCULUS.md §3.2: "`FIN(A)` has no statement of the form 'this numeral is not in this domain' and cannot have one"
CALCULUS.md line ~183.

Literally false: `¬Ω_q(n̄)` is a well-formed sentence of `L*` and is expressible.
What is true is that `FIN(A)` cannot *prove* it — the model with every
`Ω_q` = universe refutes it (this is Theorem 3.2(⇐)'s argument, correctly
reported two paragraphs earlier). Fix: "can never prove one".

### 11. CALCULUS.md §3.2: "AST proves consistency of its set theory for proofs of FN length"
CALCULUS.md line ~199.

Per the source note: AST proves `Con_F(ZF_Fin)` (FN-length proofs of the
*set-level* theory ZF_Fin), and `AST + ¬Con_F(AST)` is consistent — i.e. AST
does **not** prove its own FN-length consistency. If "its set theory" is meant
as "the set theory inside it", the sentence is correct but ambiguous; read as
self-consistency it is false.

### 12. `hasLast` means "K is not closed under successor", which equals "has a last event" only via the stipulations
`Graded.lean:1108–1143`.

`hasLast := ¬∀x^K (Sx ∈ K)`. In every stage `K` is an initial segment; `Sx`
denotes iff `x+1 ≤ cap K`, so the formula holds iff `cap K` is finite — fine.
But note the formalization relies on `succ` being *strict*: the formula also
holds in a hypothetical stage where successor failed mid-range, which the
initial-segment semantics rules out. Correct as written; just note the
equivalence is a theorem about this semantics, not a translation of the
English phrase. `hasLast_underivable` is stated for all `ok` and all `m`, so
"from nothing or from the graded theory" is covered (underivability in the
larger `T1` implies underivability in the empty theory).

## What I checked and found correct

- `sound` (336): all 22 rules verified against the semantics case by case;
  `allE`/`exI` membership premise is exactly what blocks the wave-one
  unsoundness (`closed_term_escape` verified: on `tiny`, `∀x^{K0}(x=0)` holds,
  `E(S0)` holds, `S0=0` fails, `S0 ∈ K0` fails).
- `flat_step_fails`, `expK_plus_one_fails`: both countermodels check out;
  `expKStep` correctly uses the `iota`-bridged cross-sort equation.
- `stage_complete` (618): both directions correct; uses `top_spec`, `carnap`,
  `decides`, classical byContradiction — honestly labeled "proved classically"
  in LEAN.md. `bounded_countermodel` correct.
- `arrived_iff` (911): iff is exact (`n ≤ m+w ∧ n ≤ m+k`); both directions
  verified.
- `short_consistent` (832): genuine relative consistency via the stage model.
- `feasibility_lower_bound`, `reach_needs_laws`,
  `doubling_upper_bound`, `reach_needs_laws_doubling`: proofs are soundness
  applied to `stageOf`; `restrict` correctly collects one grade per
  step/adder leaf; the arithmetic (`below_step`, `below_range`,
  `doubling_grow`) checks out. Subject to findings 1–3, the statements are
  true as written.
- `chain`, `doubling_chain`, `step_term`, `step_num`, `memEq`,
  `exAllContra`, the substitution algebra, `holds_*` lemmas, `Pr`, `Diagram`,
  `Cases`: all correct plumbing, no vacuous statements found among them.
- `t1_valid`/`add_valid`: the grade-step arithmetic (`below_step` + `grow`)
  is correct, including the multiplicity of `below`.
- §3.2 Mycielski 1986 paragraph: axioms 1–5, Theorems 3.2 and 4.1, the
  "one index step absorbs one application" and exchange-schema-fails
  claims all match source note 51 (the `∃y^{K1} y=SSx` false / `∃y^{K2}`
  true example at `x=m` in `stageOf linear G` verifies numerically).
- §3.2 AST paragraph items on `c ∈ FN`, inconsistency of `c ∉ FN`, cut
  closure, FN-having-no-last-element match source note 52.
- Deductoids being finite trees is explicit at 1981 p. 276, so counting
  *tree* axiom leaves matches the source's own proof shape.
