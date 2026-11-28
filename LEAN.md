# Finite stages, FEAS and the Parikh bound in Lean

From `lean/`, run `lake build` with the pinned Lean 4.36.0 toolchain. The four modules (`Graded`, `Sazonov`,
`Parikh`, `ZfTransfer`) import only `Init`. The umbrella `Feasnum.lean` checks nine negative controls and prints the
axioms of 67 theorems and proof objects. `lake env leanchecker Feasnum` replays the kernel checks.

Measured on the build box at the commit that introduced `Graded.lean`: a clean `lake build` took 14.3 s wall and
29.2 s CPU (user plus system, including Lake) with a peak of 0.8 GB; the build directory is 12 MB.

## The graded calculus

The calculus, its stages and what the theorems mean are specified in [CALCULUS.md](CALCULUS.md) §§2–3. Terms are
intrinsically sorted with scoped variable indices. `evalTerm` returns `none` when a value leaves its series and
propagates undefined arguments. A stage gives each series a bound that may be absent (the series is all of ℕ) and
each grade a bound that grows with the grade. [Graded.lean](lean/Feasnum/Graded.lean)

| Lean result | Statement |
|---|---|
| `D` | Natural deduction. `allE` and `exI` take a derivation of `t ∈ b` as second premise. `carnap` proves `∀x^b A` from the cases `0..N` and a proof that `N+1` is outside the range of `b`. |
| `sound` | A derivation from laws true in a stage has a true conclusion there. Every stage, finite or not. |
| `stage_complete`, `bounded_countermodel` | For a stage with finite series: a closed sequent of the full first-order language is derivable from the stage's signed atomic diagram exactly when it is true in the stage. This is the textbook fact that a finite structure with names for its elements is axiomatised by its diagram and domain closure. The biconditional is proved classically. |
| `hasLast_finite`, `hasLast_underivable` | "`K` has a last event" holds in every stage with finite `K` and is not derivable from the graded theory. Truth in all finite stages is strictly more than derivability. |
| `t1_valid`, `add_valid` | The graded theory, and graded addition, hold in the stage built from a growth sequence `r` and a list `G` of grades: grade `w` is `0..r(#{g ∈ G : g < w})`. |
| `feasibility_lower_bound`, `reach_needs_laws` | A derivation that `K` reaches `n` from the base `m`, successor axioms at the grades in `G` and any axioms true in the stage `0..m+|G|` exists only if `n ≤ m + |G|`. With the successor axiom at every grade and, as axioms, every formula true in all stages whose long series is all of ℕ, such a derivation has at least `n − m` axiom leaves. Stripped of names: a theory whose only range-extending axioms are `|G|` unit steps has a model whose short series is `0..m+|G|`. |
| `reaches_iff`, `arrived_iff` | With successor axioms at grades `0..k−1`: "`K` reaches `n`" is derivable iff `n ≤ m + k`; `n ∈ (K,w)` is derivable iff `n ≤ m + w` and `n ≤ m + k`. |
| `growth_upper_bound` | For any theory true in the stage built from a growth sequence `r` and a list `G`: "`K` reaches `n`" is derivable only if `n ≤ r(|G|)`. |
| `short_consistent` | `¬(K reaches θ)` is consistent with the successor axioms at the grades in `G` when `m + |G| < θ`. |
| `doubling_upper_bound`, `doubling_chain`, `reach_needs_laws_doubling` | With graded addition at unit cost the bound is `n ≤ (m+1)·2^{|G|}`, and `m·2^k` is derived from `k` adder axioms. |
| `step_term` | The 1981 successor arrow as a derived rule: `t ∈ (K,w)` and the step axiom at `w` give `S t ∈ (K,w+1)`. |

Negative controls, each a proved countermodel: `Teeth.closed_term_escape` (the wave-one rule with premise `E(t)`:
both premises true and the conclusion false at `t = S 0`, and the membership premise false); `Teeth.flat_step_fails`
(a successor axiom whose witness stays at the same grade); `Teeth.expK_plus_one_fails` (graded exponentiation inside
`K`); the pair `doubling_chain` / `arrived_iff` (adding unit-cost addition breaks the linear bound: `4 ∈ (K,2)` from
base 1 with two adders, underivable with two successor axioms).

`Graded.lean` replaces `MsptSemantics.lean` (instantiation certified by a syntactic arrow grammar; completeness only
for quantifier-free sequents) and `RangeAudit.lean` (arithmetic lemmas about `≤` on ℕ under suggestive names).

## Set-theoretic transfer

[ZfTransfer.lean](lean/Feasnum/ZfTransfer.lean) is described, theorem by theorem, in [ZF.md](ZF.md), section "Where
the transfer breaks". Its header lists which statements are textbook facts.

## Q4a–Q4c · Sazonov

`FEAS₀` contains the fourteen closed sentences in the review. `FEAS` appends the Main Axiom. `ν(n)` expands from zero by adding one. The calculus is classical one-sided LK in negation normal form, with weakening, reusable contexts, atomic identity, reflexivity, and neutral atomic equality replacement. Strong quantifier steps shift the entire side context for the fresh eigenvariable. [Sazonov.lean](lean/Feasnum/Sazonov.lean)

| Lean result | Mathematical content |
|---|---|
| `base_sound`, `feas0_nat_sound` | Every base sentence holds in ℕ. Lean's core binary-recursive `Nat.log2` and its power inequalities prove DOUB, LOG_MONO and LOG_LE for arbitrary inputs. The interpretation also checks both logarithm equations and all order, successor and addition axioms. |
| `feas_metatheorem` | Every cut-free derivation of FEAS ⇒ ⊥ has a term with at least 2¹⁰²⁴ leaves. Its maximum AST size is at least 2¹⁰²⁵ + 1, and its maximum parenthesised infix size is at least 4·2¹⁰²⁴ + 3. Each maximum counts expanded terms throughout the proof, including quantifier witnesses. |
| `m_numeral_lower_bound` | For 1 ≤ n ≤ 1024, every cut-free derivation of FEAS ⇒ M(ν(n)) has at least 2ⁿ leaves in one term occurrence. |
| `s_zero`, `not_s_ten`, `m_zero`, `m_successor` | Four explicit Fact 4 proofs. The proof of ¬S(ν(10)) opens the Main Axiom at the eigenvariable and uses antisymmetry. The successor proof doubles the opened M-witness using DOUB and NZ_DBL. All four typecheck with Cut disabled. |
| `Teeth.cutFive`, `Teeth.cut_size`, `Teeth.cut_breaks_bound` | The Cut `#tooth` proves M(ν(5)) with maximum leaf count **11**. Each cut on the preceding existential lets the next proof double an eigenvariable. The cut-free lower bound for this conclusion is **32**. |

`main_cutoff` proves the Main Axiom matrix holds at exactly the values below 2¹⁰²⁴. The metatheorem uses a witness interpretation of the proof tree. Each weak existential must supply an actual term and fit its instantiated matrix into the proof's measured budget. Strong universals can be accepted immediately in this interpretation. At the root, a negated base axiom cannot supply a true witness. A witness against the Main Axiom has value at least 2¹⁰²⁴ and places both logarithms in its matrix. For an M-goal the other possible witness directly has value at least 2ⁿ. These are lower bounds for the embedded LK calculus. Translation from every presentation of normal natural deduction and Sazonov's NK′ normalization question are separate results.

## Q3b · Parikh

| Lean result | Mathematical content |
|---|---|
| `missed_point` | Fewer than m charged successor inputs miss some c < m. The initial segment x ≤ c contains zero, excludes m, is downward closed, and satisfies every listed successor instance. |
| `interval_countermodel` | For N charged successor, sum or product instances, N+1 disjoint bands suffice. Choose a band containing no output and take F(x) to mean x < 2^(2^i). Zero and one are inside. Any operation escaping the cut on inputs inside must land in the omitted band. |
| `copies_le`, `sylvester_four` | A group of q witnesses changes d copies to d(1+qd). Splitting groups into unit steps bounds a round by S_b, where S₀ = 1 and S_{b+1} = S_b(S_b+1). Four unit steps give 1806 > 2¹⁰. |
| `W_zero`, `W_one`, `W_mono`, `leaf_copying` | With at most R rounds, W maximizes S_b·W_{R−1}((k−b)S_b) over 0 ≤ b ≤ k. The zero choice skips a round. An elimination trace may prune branches. Its final marked leaf count is at most n·W_R(k), with W_R(0) = 1 and W₁(k) = S_k. |
| `parikh_22a`, `parikh_22b`, `ground_conservation_22a`, `ground_conservation_22b` | The leaf bound supplies the size hypotheses for the two countermodels. Instantiating a grounded consequence with the constructed F yields any F-independent conclusion. The input is a numerical trace of sequential elimination and the resulting ground instances. Translation of an arbitrary old-theory proof into that trace, epsilon substitution and syntactic deskolemisation lie outside these theorems. |

The interval `#tooth` proves the printed union of bands omits zero for **every** i. The k=0 control chains three successor instances to contradict ¬F(3). The matrix-rank control constructs a tree using one successor leaf and fifteen instantiations, each on a quantifier-free matrix. It yields the jump to 128, exceeding the printed bound 120. `Jump.lemmaUse` generalizes a jump under closed universal hypotheses and reuses it under an assumption. The counters charge each use of that assumption. [Parikh.lean](lean/Feasnum/Parikh.lean)

All object-theory axioms are syntax or constructors. The printed Lean dependencies of the audited items are subsets of `propext`, `Quot.sound` and `Classical.choice`. [Umbrella audit](lean/Feasnum.lean)
