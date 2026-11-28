# CALCULUS: Many-Series Partial Terms, Arrows, and Collation

A calculus of partial terms over several number series, with graded ranges after Esenin-Volpin 1961 (pp. 202–212)
and 1981 (pp. 274–293), and Beeson's logic of partial terms. Sections 2–3 are mechanised in Lean; section 4 specifies
the occurrence calculus implemented in Rust.

---

## 1. What `T_1[θ]` assumed that Esenin-Volpin explicitly rejected

On p. 202 of his 1961 Warsaw paper, Esenin-Volpin rejects four premises of traditional arithmetic:
- **(a) Categoricity** of a single natural number series $0, 0', 0'', \dots$;
- **(b) Everywhere-defined $+, \cdot, a^b$** on a concrete natural series (analysing Landau on p. 204: superposing
  $\lambda n(n+b)$ into a total binary $a + b$ on a short series is a *petitio principii*; $+, \cdot, a^b$ are **partial**);
- **(c) Mathematical induction** from $n$ to $n + 1$;
- **(d) Uncosted external detachment** ($\vdash A$ and $\vdash A \supset B \implies \vdash B$ without joining and
  identifying their occurrences, pp. 204–205, 212).

Parikh's $T_1[\theta]$ (`artifact/THEORY.md`) grants (a), (b), and (d): $2^x$ is a total function symbol of a
one-sorted signature with unit-cost $\Pi_1$ equations `SuccExp0`, `ExpStep`, `ZeroAdd`, `ExpCong`, and formula
identity is $O(1)$ by hash-consing. The calculus below drops (a), (b) and (c). Costed identification, (d), is the
subject of §4 and is not part of the Lean calculus.

---

## 2. The graded calculus (`lean/Feasnum/Graded.lean`)

This section specifies the calculus that is mechanised. Section 2.4 says how the Rust checker `mspt_check` differs.

### 2.1 Syntax

- **Sorts.** Two series: `K` (short) and `N` (long).
- **Slots.** A bound variable carries a slot `b = (sort, grade)`. The grade is a natural number `w` or absent.
  `x^{K w}` ranges over the part of `K` that has arrived by grade `w`; `x^{K}` ranges over all of `K`.
- **Terms.** Variables, numerals `n`, `S t`, `t + u`, `t · u` inside one sort; `exp(t) : N` for `t : K` or `t : N`;
  the inclusion `ι(t) : N` for `t : K`. There is no exponential into `K`. Every operation is partial.
- **Atoms.** `t ∈ b` ("`t` denotes an event of its series inside the range of the slot `b`") and strict equality
  `t = u` (both sides denote the same event). Definedness `E(t)` is `t ∈ (sort, –)`.
- **Formulas.** `⊥`, atoms, `→`, `∧`, `∀x^b`, `∃x^b`. Minimal logic plus ex falso; no excluded middle.

### 2.2 Rules

Propositional rules and `∀I`, `∃E` are the usual ones. The rules that differ from ordinary logic:

| Rule | Premises | Conclusion |
|---|---|---|
| `allE` | `∀x^b A` and **`t ∈ b`** | `A[t]` |
| `exI` | `A[t]` and **`t ∈ b`** | `∃x^b A` |
| `memVar` | `x` bound with slot `b` | `x ∈ b` |
| `memUp` | `t ∈ (s, w)`, `w ≤ w'` | `t ∈ (s, w')` |
| `memFull` | `t ∈ b` | `E(t)` |
| `memSucc`, `memAdd`, `memNum` | `S t ∈ b`; `t + u ∈ b`; `n ∈ b` and `k ≤ n` | `t ∈ b`; `t ∈ b ∧ u ∈ b`; `k ∈ b` |
| `refl`, `strictL/R`, `substEq` | `t ∈ b`; `t = u`; `t = u` and `A[t]` | `t = t`; `E(t)`, `E(u)`; `A[u]` |
| `numSucc`, `numAdd`, `numIota` | `E(S n)`; `E(n + k)`; `E(ι n)` | `S n = n+1`; `n + k = n+k`; `ι n = n` |
| `memZero`, `memIota` | none; `E(ι t)` | `0 ∈ b`; `E(t)` |
| `carnap` | `(i ∈ b → A[i])` for each `i = 0..N`, and `¬(N+1 ∈ b)` | `∀x^b A` |

The second premise of `allE` and `exI` is a derivation in the calculus. Wave one printed the rule with the premise
`E(t)` and a root-time test on the variable dependencies of `t`; that rule is unsound for closed `t` (grade-0 range
`{0}` inside the series `{0,1}`: `∀x^0 (x = 0)` and `E(S0)` hold, `S0 = 0` does not). Here the instance cannot be
formed, because `S0 ∈ (K,0)` is not derivable; `Teeth.closed_term_escape` is the countermodel.

There is no base parameter and no weight assignment in the calculus. What 1981 pp. 276–288 computes as arrows and
weights appears as derivations of membership:

- the copy arrow `x̄ → ȳ` is `memVar` then `memUp`;
- the successor arrow `x̄ → S(ȳ)` with `w(x̄) ≥ w(ȳ) + 1` is the derived rule `step_term`: from `t ∈ (K,w)` and the
  axiom `∀x^{K w} ∃y^{K w+1} (y = S x)`, `S t ∈ (K, w+1)`. Each use spends one axiom;
- the closed-term floor of pp. 287–288 is `memNum` from the base axiom `m ∈ (K,0)`;
- `carnap` is the rule (Ca) of p. 277 for a range that has been exhausted. The premise that the range stops at `N`
  is itself a formula of the calculus.

### 2.3 Stages

A **stage** assigns to each series an initial segment of ℕ (finite, or all of ℕ) and to each grade of a series an
initial segment that grows with the grade. Operations are the usual ones cut off at the end of the series; a term
denotes when every intermediate value fits. `t ∈ b` holds when `t` denotes a value inside both the series and the
range of the grade. Quantifiers range over the slot's range.

That ranges are initial segments is a stipulation of the semantics, and `carnap`, `memSucc`, `memAdd`, `memNum` and
`memZero` are sound because of it: if a range could have a gap, exhausting `0..N` and excluding `N+1` would not
exhaust it. Esenin-Volpin's ranges are initial parts of a process (1981 pp. 279–282).

### 2.4 The Rust checker is a different formulation

`kernel/src/mspt.rs` checks derivations with the `E(t)` premise and solves grades at the root from the recorded
arrows, with the closed-term floor added as a separate constraint. The Lean calculus has the membership premise
instead. No translation between the two is proved. The line counts in [`MSPT.md`](MSPT.md) are counts of
`mspt_check` derivations; the theorems below are about Lean derivations, which Lean's kernel checks directly.

---

## 3. Theorems (`lean/Feasnum/Graded.lean`)

Each is stated first as it is, then with the domain names removed.

**Soundness** (`sound`). A derivation from laws true in a stage has a conclusion true in that stage. This holds for
every stage, including the one in which both series are all of ℕ. *Without the names:* induction on derivations.

**Completeness, one stage at a time** (`stage_complete`). For a stage whose series are finite, and any closed
sequent `H ⊢ a` of the full language: it is derivable from the stage's signed atomic diagram exactly when it is true
in the stage. *Without the names:* a finite structure in which every element has a name is axiomatised by its
diagram and the domain-closure rule. The domain-closure rule is `carnap`. `bounded_countermodel` is the same for a
finite list of candidate stages.

**No completeness for the class of finite stages** (`hasLast_finite`, `hasLast_underivable`). "`K` has a last event"
is true in every stage with a finite `K`. It is not derivable, from nothing or from the graded theory, because the
stage `K = N = ℕ` is a model. So truth in all finite stages is strictly more than derivability, for this and for any
calculus sound in ℕ.

**The graded theory.** Axioms, for a base `m`: `m ∈ (K,0)`; for each permitted grade `w`,
`∀x^{K w} ∃y^{K w+1} (y = S x)`; `∀x^K ∃y^N (y = exp x)`; `∀x^K ∃y^N (y = ι x)`. No axiom says that `K` is short.

**Lower bound** (`feasibility_lower_bound`, `reach_needs_laws`). Let "`K` reaches `n`" be `∃x^K (ι x = n)`. From the
graded theory with successor axioms at the grades in a list `G`, plus any further axioms true in the stage described
next, a derivation that `K` reaches `n` exists only if `n ≤ m + |G|`. Consequently, in the theory with the successor
axiom at every grade, plus as axioms every formula true in all stages whose long series is all of ℕ (`TradTruths`:
this contains the 1961 postulate Trad, "`2^n` is everywhere defined in `N`", and far more, including every true
first-order sentence about `N`), any derivation that `K` reaches `n` has at least `n − m` axiom leaves. Derivations are
trees with cut (`→I`/`→E` on arbitrary formulas) and with `carnap`; 1981 p. 276 also takes deductions as trees.
*Without the names:* a theory whose only range-extending axioms are `|G|` unit steps has a model in which the short
series is `0..m+|G|` (and the long one is all of ℕ); the theorem is soundness applied to that model. The same shape as
Parikh's Theorem 2.2.

**Exactness** (`reaches_iff`, `arrived_iff`). With successor axioms at grades `0..k−1`, "`K` reaches `n`" is
derivable exactly when `n ≤ m + k`, and `n ∈ (K,w)` exactly when `n ≤ m + min(w,k)`. So the lower bound is not
vacuous and not improvable: `k` successor axioms and one use of the inclusion axiom reach `m + k`.

**The postulate is free below the bound** (`short_consistent`). Adding `¬(K reaches θ)` as an axiom is consistent
with the successor axioms at the grades in `G` whenever `m + |G| < θ`.

**What the bound depends on** (`doubling_upper_bound`, `doubling_chain`, `reach_needs_laws_doubling`). Add graded
addition at unit cost, `∀x^{K w} ∀y^{K w} ∃z^{K w+1} (z = x + y)`. Then a derivation that `K` reaches `n` exists only
if `n ≤ (m+1)·2^{|G|}`, and `m·2^k ∈ (K,k)` is derived from `k` such axioms. With `m = 1`, `2^1024` is reached with
1,024 adder axioms. The stage is built from a growth sequence `r` and the list `G`: the range of grade `w` is
`0..r(c)` where `c` counts the entries of `G` below `w`. For `G = 0..k−1` and `r(i) = φ^i(m)` this is the
construction of 1981 p. 293 (ranges defined by iterating a majorant `φ` of the admitted functions). `growth_upper_bound`
states the bound for any `r` and any theory true in that stage; `φ(e) = e+1` and `φ(e) = 2e` are the two instances
worked out with matching derivations. For graded exponentiation into `K` (`∀x^{K w} ∃y^{K w+1} (ι y = exp x)`) the
sequence is a tower, and `k` axioms reach a tower of height `k`. So the bound is a statement about which operations
a theory closes at unit grade cost, not about proof length as such.

### 3.1 What this does and does not vindicate in Esenin-Volpin

Vindicated, for this calculus:

1. *1961 pp. 203–204:* a series can contain `0`, be closed under successor in the sense available to a proof, and
   still not contain a number equivalent to a given `θ` of a longer series. Here that is not a postulate: every
   proof with fewer than `θ − m` axiom leaves has a model in which `K` stops before `θ`, even granting Trad for `N`.
2. *1961 p. 204, premise (b):* the result needs `+` on `K` to be partial. With addition closed at unit cost the
   bound becomes exponential and `2^1024` is reached in 1,024 steps. So the refusal of total `+` is doing the work,
   and exactly that much work.
3. *1961 p. 206, the shape of the consistency proof.* There the system is arbitrary (the target is set theory): given
   a contradiction of length `l₀`, a model is sought in which every theorem with a proof shorter than `l₀` is true.
   What is proved here has that shape for one small system only, the graded arithmetic of a short series: the model
   is computed from the axioms a proof uses.
4. *1981 pp. 280–288:* ranges semi-closed under the arrows of a proof exist. The instantiation rule needs more than
   definedness of the term (`closed_term_escape`); the closed-term bound of pp. 287–288 is the rule `memNum`, which
   holds because ranges are initial segments.
5. *1981 p. 293:* admitting further functions by iterating a majorant in the definition of the ranges is sound
   (`t1_valid`, `add_valid` for arbitrary growth sequences).

Not vindicated:

1. Nothing here concerns `ZF`. The 1961 claim is a consistency proof for set theory; see [`ZF.md`](ZF.md).
2. The bound is a theorem of ordinary mathematics (Lean, with induction on ℕ and classical logic) about the calculus.
   It is not a proof acceptable by the standards the 1961 paper sets for itself.
3. `θ` is not shown infeasible in any absolute sense: `arrived_iff` gives a derivation with `θ − m` steps.
4. 1981 p. 293 undoes the specific claim about a specific number: once a majorant `φ` of the admitted functions
   defines the ranges, the short series of a proof with `k` steps has length `φ^k(m)`. For the arithmetic that
   paper wants (primitive recursive functions), no number named by a closed term is out of reach of a short proof.
5. The count is of axiom leaves of a tree. 1981 pp. 306–307 proposes axioms `SP1_d`/`SP2_d` (a closed theorem implies
   its uniform shift by `d` grades). If a shifted copy of a lemma cost one line, a proof that `K` reaches `θ` could
   have `O(log θ)` lines while still using `θ − m` distinct grades. Whether such a rule can be added with a cost
   that keeps the bound is open ([`OPEN.md`](OPEN.md)).
6. The 1961 thesis about *apparent* contradictions (identification not achievable in time) is a different
   mechanism; [`APPARENT.md`](APPARENT.md) finds that structural collation is cheap on the 124-line refutation.

### 3.2 Relation to Mycielski and to Vopěnka's alternative set theory

Both were read from the papers: [`sources/51-mycielski-1981-1986.md`](sources/51-mycielski-1981-1986.md),
[`sources/52-vopenka-ast.md`](sources/52-vopenka-ast.md).

**Mycielski 1986, `FIN(A)`.** Quantifiers are relativised to predicates `Ω_q` indexed by rationals, inner quantifiers
to larger indices; every function symbol maps `Ω_p` into `Ω_q` for every `p < q`; an exchange schema makes any two
regular relativisations above the parameters equivalent. Theorem 3.2: `A ⊢ σ` iff `FIN(A) ⊢ σ'`. Theorem 4.1: `A` is
consistent iff every finite part of `FIN(A)` has a finite model, by Herbrand terms, depth layers and Ramsey.

- *Same:* the graded theory with the successor axiom at every grade is locally finite in Mycielski's sense, and like
  `FIN(A)` it never proves a domain bounded (the model with every range everything). `feasibility_lower_bound` is
  its local-finiteness theorem with the model computed: `m + |G|`, no Herbrand and no Ramsey.
- *Different, and decisive:* Mycielski's indices are an order with no metric. One index step absorbs one application
  of any function symbol, and indices are dense, so any finite number of applications fits between `p` and `q`. The
  grades here are a metric: one grade is one successor. The exchange schema fails in the stages above (parameter
  `x ∈ (K,0)`: `∃y^{K 1} (y = S S x)` is false at `x = m`, `∃y^{K 2} (y = S S x)` is true), and it has to, because the
  lower bound is exactly a count of grade steps. `FIN(A)` can state "this numeral is not in this domain" and can never
  prove it, since every `Ω_q` may be the whole universe.
- *Missing here:* an analogue of Theorem 3.2. `FIN(A)` proves exactly the regular relativisations of the theorems of
  `A`. The graded calculus has no base theory whose theorems it is shown to relativise. That is an open problem,
  stated in [`OPEN.md`](OPEN.md).
- Mycielski 1981 (`FIN`, constants `ω_p`) is further away: one sort, classical logic, total saturating successor,
  and axiom (1.6) puts every closed term over lower constants, including `2^{ω_p}`, below `ω_q`.

**Alternative set theory.** One series `N` (a model of PA); `FN`, the finite numbers, is a proper subclass that is a
cut closed under successor, `+`, `·` and exponentiation, with no last element and no first element above it.

- AST proves `c ∈ FN` for every closed term `c`, and `AST + (c ∉ FN)` is inconsistent. So AST's horizon lies beyond
  every name, and `2^1024` is finite in it. The graded calculus is the opposite choice: a named `θ` can be beyond the
  short series, at the price that the short series is closed under successor only with a grade increase.
- AST keeps classical logic and total operations and avoids the induction paradox by restricting induction on `N` to
  set formulas. The graded calculus has no induction and partial operations.
- The nearest common point is proof length. AST proves the consistency of finite set theory (`ZF_Fin`) for proofs of
  `FN` length and not for proofs of `N` length (it does not prove its own consistency in either sense), and its inner
  consistency theorem says no proof of `FN` length refutes a true fact
  about a finite number. `short_consistent` is the counterpart with an explicit bound: no proof with fewer than
  `θ − m` successor grades refutes `¬(K reaches θ)`.
- A finite stage is a set with a last element; AST's `FN` inside a number `α ∉ FN` is a semiset with none. Nothing in
  the stage semantics models a semiset. A potentialist semantics over growing stages would be the place to look.

---

## 4. Occurrence-Based Collation Calculus (`7c`: Real vs. Apparent Contradictions)

To test Esenin-Volpin's claim about **apparent contradictions** (`1961` pp. 205, 212–215; `1981` p. 277; `1995` p. 31)
without hash-consing in the trusted path:
- Every token written in a derivation creates a fresh **occurrence node** `OccId(u32)` stamped with its **arrival tick**
  $\tau(o) \in \mathbb{N}$ (monotone along the construction of the proof).
- `id(o_1, o_2)` is a **derived judgement**, never pointer equality:
  1. **Timeliness (`1981` p. 277):** `id(o_1, o_2)` may be formed at tick $T$ only if $\tau(o_1) < T$ and $\tau(o_2) < T$
     (both occurrences have already arrived!).
  2. **Parts-first (`1961` p. 212):** If $o_1 = c(u_1, \dots, u_k)$ and $o_2 = c(v_1, \dots, v_k)$ are composite
     formuloids/termoids with the same head constructor $c$, `id(o_1, o_2)` requires prior derivations of
     `id(u_1, v_1), ..., id(u_k, v_k)` and advances the clock by $+1$ tick.
  3. **Explicit symmetry & transitivity (`1961` p. 212–213):** `sym(id(o_1, o_2))` and `trans(id(o_1, o_2), id(o_2, o_3))`
     each cost $+1$ tick; neither holds implicitly.
- `MP` on $\Gamma \vdash o_A$ and $\Delta \vdash o_{A'} \supset o_B$ requires an explicit `id(o_A, o_{A'})` premise; a
  contradiction $o_A \land \neg o_{A'}$ is **real within budget $B$** iff total construction + arrow-product (`1961`
  p. 211 $F_p, G_p, H_p$) + `id` ticks $\le B$, and **apparent at budget $B$** otherwise.
