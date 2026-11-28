# Finite stages, FEAS and the Parikh bound in Lean

From `lean/`, run `lake build` with the pinned Lean 4.36.0 toolchain. The four modules import only `Init`. The umbrella checks six counterexamples and prints the axioms of 47 theorems and proof objects. To replay the kernel checks for **all five modules** after building, run `lake env leanchecker --verbose Feasnum`.

A full source build took 12.48 CPU seconds in the measured run. The final kernel replay took 4.20 CPU seconds. CPU time is user plus system time. The build directory occupied 12.3 MiB. Lake uses one elaboration worker per module.

## Review 7b · Finite-stage partial terms

The language has intrinsically sorted terms and scoped variable indices. `evalTerm` returns `none` on overflow and propagates undefined arguments. Strict equality requires a common *defined* value. The finite interpretation truncates successor, addition and multiplication on both carriers. Both exponential symbols land in N. [MsptSemantics.lean](lean/Feasnum/MsptSemantics.lean)

| Lean result | Mathematical content |
|---|---|
| `lpt_sound`, `mspt_graded_sound` | Soundness by induction on guarded natural deduction. Universal elimination and existential introduction require a definedness proof and an arrow to the binder's range. Substitution respects evaluation under binders. The first theorem accepts any valid theory. The second discharges the four axiom families of the graded T₁ analogue under explicit horizon inequalities. |
| `recorded_edge`, `derivation_wdc` | Each guarded rule contributes an arrow occurrence, including duplicates across modus ponens. A graded variable has its source weight, each successor adds one, and constants have no variable dependency. Composition adds the growth along a path. A cycle among the recorded graded dependencies has growth zero. |
| `lpt_completeness`, `bounded_countermodel` | Exact completeness for **closed, quantifier-free instantiated sequents** with the computed signed atomic diagram of a specified stage. `Ground.solve` constructs an ND proof of a formula or its negation by recursion. For a finite list of stage tables, failure to prove the sequent by splitting over those tables yields a member satisfying every hypothesis and falsifying the conclusion. Unrestricted first-order completeness and Mannucci's general question remain open here. |
| `t1_model`, `t1_analogue_consistent`, `t1_consistent_at_proof_weight` | The model has K-cap 64 and N-cap θ = 2¹⁰²⁴. Graded successor takes weight w to w+1, every K value has its exponential in N, and the image of K omits θ. A proof of bottom is impossible when the base plus its largest binder grade is at most 64, even if its ambient theory admits higher grades. |
| `twice_successor` | A closed proof obtains definedness twice from graded successor closure by existential elimination and strict equality. It then introduces a witness equal to S(S(0)) at weight 2. |

The first `#tooth` instantiates ∀x:K. E(x) with S(10) at cap 10 after removing the definedness premise. Its full-carrier arrow is admissible and its conclusion is false. The second plants weight-+1 total K-exponentiation using its graph. At base 4 and caps (10,16), the input 4 requires a K witness whose inclusion equals 16.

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

All object-theory axioms are syntax or constructors. [`RangeAudit.lean`](lean/Feasnum/RangeAudit.lean) additionally verifies closed-term `groundEscape`, `rangeExtensionFails`, `iterIff` ($b + k \le c$), `chainBound`, and `fixedExclusion` for sequential vs. parallel graded reuse ([`reviews/astra-wave2-critique.md`](reviews/astra-wave2-critique.md)). The printed Lean dependencies across all 47 audited items are subsets of `propext`, `Quot.sound` and `Classical.choice`. [Umbrella audit](lean/Feasnum.lean)
