# Adversarial audit — Wave-2 checkers and Lean proofs

Commit `93d0de674d2a11815b33f27f2f02915b474d3cdf` (`Integrate Wave-2 checkers, Lean RangeAudit, MM0 artifacts, and wdc fix`).
Read-only. No files in the repository or the paper archive were modified. `cargo` was not run. Lean was not replayed. The one execution was `python3 -B reviews/sazonov/bounded_cuts.py`, which only reads the tree (`sys.dont_write_bytecode`).

Verdict in one line: the cut-free Sazonov lower bound and the graded finite-stage consistency theorem are real for the calculi they define; several headline sentences attribute those theorems to a stronger statement than the formalization proves. The Δ₀-cut claim in `reviews/grok-sazonov-1995.md` §7 is false, and `bounded_cuts.py` is a genuine counterexample.

---

## 1. Lean theorems versus `LEAN.md` / `README.md` / `QUESTIONS.md`

No `sorry`, `admit`, or extra `axiom` declarations in `lean/`. The proofs are not `False.elim` shells. The gaps are scope, vacuous side conditions, and prose that outruns the statements.

### 1.1 `feas_metatheorem` — real for this LK, not for “every normal ND”

Statement (`Sazonov.lean`):

```lean
theorem feas_metatheorem (d : FromFEAS false .bot) :
    2^1024 ≤ maxLeafSize d ∧ 2^1025 + 1 ≤ maxAstSize d ∧ 4 * 2^1024 + 3 ≤ maxInfixSize d
```

`FromFEAS false` is cut-free one-sided LK. The constants are tight for this metric, not padded:

- `Approx` reads a weak existential by a concrete witness term denoted at `origin` (every variable is `atom 0`).
- `counts` gives `val ≤ leaves` and `leaves ≤ ops + 1` for every term.
- Negation of `MainAxiom` is existential. `main_cutoff` is `v.log2.log2 < 10 ↔ v < 2^1024`, so any witness has value ≥ 2^1024, hence ≥ 2^1024 leaves.
- The AST and infix bounds are the size of `ll t = log (log t)`, i.e. the witness plus two logarithm nodes. For a minimal sum of 2^1024 ones (`ops = leaves − 1`) that is exactly `2^1025 + 1` and `4·2^1024 + 3`. The `change` lines that rewrite `((ll u).den).size` are definitionally that quantity.

This is a lower bound, not an existence proof. Lean contains no cut-free derivation of `⊥` of that size. The matching upper bound lives in the Python suite (Fact 5 / the Herbrand witness), outside the Lean kernel.

Not vacuous in the `nomatch d` sense: a small derivation would put either `⊥` or a negated axiom into `Approx`, and both are impossible below the bound (`base_no_witness`, `main_witness`). It is still only a Π₁ statement. If this LK happened to prove nothing, the inequality would remain true. The argument does not need that accident: `Teeth.cutFive` shows the same calculus with cuts proves `M(ν(5))` at leaf size 11.

Where the prose overreaches:

- `QUESTIONS.md` Q4b asks for every **normal classical natural deduction**. The status paragraph says Q4b is mechanised by `feas_metatheorem`. `LEAN.md` is more careful (“lower bounds for the embedded LK”; ND translation and NK′ normalisation are “separate results”). The status line erases that caveat.
- `Approx` sets `.all _ => True`, and the eigen case of `lk_witness_sound` is `True.intro`, ignoring the premise. Universals are free. That is sound for *this* end-sequent, because `FEAS.map Form.neg` contains no universal (negations of the universal axioms are existential, and the goal is `⊥`). It is not a truth-soundness theorem for the calculus. A false universal dropped into the sequent would be treated as already approximated.
- Witnesses are evaluated at `origin`. An open term such as `a+a` denotes `0`. The open-term abbreviation that breaks §7 cannot appear as a cut-free witness in this semantics. That is a property of the embedding, and it is why the Lean theorem does not contradict `bounded_cuts.py`.

`m_numeral_lower_bound` is the same extraction, for `1 ≤ n ≤ 1024` (the lower hypothesis is unused: `_hn`). The `n ≤ 1024` cap is essential for the branch that goes through the Main Axiom witness (`2^n ≤ 2^1024`). For `n > 1024` the review’s own ex-falso route is a different theorem and is not claimed here. Not vacuous.

### 1.2 `mspt_graded_sound`, `t1_analogue_consistent`, `t1_consistent_at_proof_weight`

`mspt_graded_sound` is `lpt_sound` applied to `t1_model`. The model check for graded successor, total `exp : K → N`, and exclusion of `θ` is a real induction, under `m + W ≤ K_cap`, `K_cap < θ ≤ N_cap`, and `2^K_cap ≤ N_cap`.

`t1_analogue_consistent` is

```lean
¬ Nonempty (D (T1 W) m [] .bot)    given m + W ≤ 64
```

on `concrete = ⟨64, 2^1024⟩`. Non-vacuous: `t1_model` shows the four axiom families hold, and `twice_successor` inhabits a non-absurdity (`∃ y^{2}. y = S(S(0))`). It is consistency of a **grade-bounded** theory on a 64-element initial segment, which is what `LEAN.md` says. It is not consistency of classical `T₁[2^1024]`.

`t1_consistent_at_proof_weight` really does tolerate a larger ambient `T1 V`. `restrict_laws` keeps a step axiom only when its displayed grade is ≤ `d.maxWeight`, and `Form.weight` of `successor w` is `w+1`. A high-grade step cannot hide in a low-weight proof. The “even if the ambient theory admits higher grades” sentence is accurate.

`lpt_completeness` is exactly what `LEAN.md` says: closed `Ground` formulas (atom, `⊥`, `∧`, `→` only — no `∨`, no quantifiers) against the diagram of one stage. `Ground.solve` is constructive. The biconditional uses `Classical.byContradiction` on the hypothesis side. `README.md`’s “constructive diagram completeness” describes `solve`, not the biconditional.

### 1.3 `parikh_22a/b` and `ground_conservation_22a/b` — conditional on a trace the user must supply

```lean
theorem parikh_22a (run : Elimination r k n xs.length) (h : n * W r k < m) :
    ∃ c < m, SuccessorCut xs m c
```

`Elimination` is a numerical ledger (groups of witnesses, inequalities for surviving leaves). It is not a derivation in `T₁`. `LEAN.md` says the translation of an old-theory proof into that trace, epsilon substitution, and deskolemisation lie outside the theorems. That sentence is the whole theorem.

`QUESTIONS.md` Q3b asked to mechanise repaired 2.2a **and** to test whether any `T₁` derivation violates the printed bound. The status line lists `parikh_22a/b` as the mechanisation and does not repeat `LEAN.md`’s caveat. A trace can be instantiated with a short `Elimination` that no `T₁` proof produces; the theorem will still emit a cut. That does not decide Q3b’s second half.

`ground_conservation_22a` is semantic, not proof-theoretic conservation. The extra premise is

```lean
∀ F, F 0 → ¬ F m → (downward) → (closed on xs) → P
```

and the proof instantiates `F` with `(· ≤ c)`. Any `P` follows when every such `F` yields `P`. There is no object-language derivation of `P` in the statement. Calling it conservation matches `LEAN.md`’s gloss (“instantiating a grounded consequence”) and does not match a conservation theorem.

`SuccessorCut.zero` (`0 ≤ c`) and `SuccessorCut.downward` (transitivity of `≤`) hold for every `c : Nat`. The only content of `missed_point` is the pigeonhole plus “a charged input strictly below the missed point cannot step onto it.” The packaged “initial segment” story is those two tautologies plus that pigeonhole.

`interval_countermodel` repairs the band that omitted `0` (`threshold i = 2^(2^i)`, cut `x < threshold i`). `Teeth.printed_intervals_omit_zero` records the old bug. The `band` default of `0` for values `< 2` can mark band `0` occupied when the output is not in it. That only shrinks the set of candidate bands; with `n` outputs and `n+1` candidate indices a free band in `0..n` remains. I did not find a counterexample to the existential.

`W` matches the recurrence `LEAN.md` prints (`max` of `S_b · W_{r-1}((k−b)·S_b)`). `sylvester 4 = 1806 > 2^10` is `decide`. `Elimination.done` at budget `0` sets `out = n` and ignores leftover rounds; `W r 0 = 1`, so the leaf inequality stays tight. Not a hole.

### 1.4 `RangeAudit.lean` — arithmetic with suggestive names

`LEAN.md` says the module verifies closed-term `groundEscape`, `rangeExtensionFails`, `iterIff` (`b + k ≤ c`), `chainBound`, and `fixedExclusion` for sequential versus parallel graded reuse.

What is actually proved:

| Name | Statement | What it is not |
|---|---|---|
| `groundEscape` | `(∀ n ≤ 0, n = 0) ∧ (1 ≤ 1) ∧ (1 ≠ 0)` | No term, no slot, no Carnap rule, no closed witness. The comment above it (“t = successor of zero… no free slots”) describes a different theorem. |
| `rangeExtensionFails` | `b < c → ∃ p, (∀ n ≤ b, p n) ∧ ¬ (∀ n ≤ c, p n)` | The witness is `p n := n ≤ b`. |
| `iterIff` | `Iter b c k ↔ b + k ≤ c` | Metatheoretic `Nat` arithmetic. The biconditional itself is what `LEAN.md` claims, and it is proved. |
| `chainBound` / `chainAttained` | A chain of `k` strict `+1` edges needs `w k ≥ w 0 + k`; `id` attains it | `chainAttained`’s edge proof is `Nat.le_refl`. |
| `fixedExclusion` | `θ ≤ base + k → ¬ ∃ cap < θ, Iter base cap k` | Sequential obstruction only. Parallel reuse (max weight 1) is not a theorem in this file. |

The real closed-term escape check is `zf_checks.rs` `ground_escape`: a one-case Carnap proof of `∀α. α = α₁` cannot be instantiated at `α₂`. Attributing that result to `RangeAudit.groundEscape` (`LEAN.md`, `reviews/astra-wave2-critique.md`, `reviews/README.md`) is a false citation.

---

## 2. `bounded_cuts.py` versus Sazonov 1995 §6 / review §7

Executed:

```text
python3 -B reviews/sazonov/bounded_cuts.py
closed bottom, 16505 DAG nodes, bounded detours {'ex': 1024, 'and': 1}
sizes {'lambda': 1026, 'alpha': 2051, 'pi': 4101}
```

The script’s own checker (`feaslib.check_nd`) accepts the derivation: root formula is closed `⊥`, every `ax` node’s formula is the pinned `FEAS_AXIOMS` entry (the fourteen `FEAS₀` sentences plus `MAIN`). Eigenvariable side conditions are checked inside `exE` (the minor must open the matrix; the eigenvariable must not escape into the conclusion or into other open assumptions).

The 1,024 cuts are the loop `for i in range(1024)`. At stage `i` the open fact is `Q_i(a)` with `a` an eigenvariable (initially the closed witness `1`). `DOUB` and `NZ_DBL` give `Q_{i+1}(a+a)`. `LE_REFL` on `a+a` packages

```text
∃v (v ≤ a+a ∧ v ≠ 0 ∧ ν(i+1) ≤ log v)
```

introduced by `exI` at witness `a+a` and immediately eliminated by `exE`. The next eigenvariable replaces `a`. After 1,024 steps, `ν(1024) ≤ log w`. `prove_ten_le_log_nu1024`, `LOG_MONO`, and `LE_TRANS` yield `ν(10) ≤ log log w`, which contradicts `MAIN` at `w`.

The leaf maximum is **not** produced by the cut chain. Each cut term `a+a` has two variable leaves. The maximum is the term `ν(512)+ν(512)` inside `prove_u_eq(10)`, which `prove_ten_le_log_nu1024` calls. `lam(ν(n)) = n+1`, so `lam(ν(512)+ν(512)) = 1026`, `alpha = 2051`, `pi = 4101`. Those are the review’s own Fact 5 figures, inherited by the lemma. The measured triple matches.

There is also **one** quantifier-free conjunction detour (`cuts['and'] == 1`). `bounded()` returns true for quantifier-free `∧`, so the assert does not forbid it. The module docstring (“Only bounded existential formulas are introduced and then eliminated”) is stricter than the checker. The conjunction detour does not abbreviate the tower; the existential chain does. `astra-wave2-critique.md` §4 already records this extra detour. `QUESTIONS.md` Q4e’s “1,026 leaves / 16,505 ND nodes” matches the run.

### The condition that restores `λ ≥ 2^1024`

Review §7 (`grok-sazonov-1995.md` lines 279–286) argues: if every **closed** term has value `< 2^1024`, then every closed Main-Axiom instance is true in `ℕ`, and Δ₀ cuts and Δ₀ induction preserve truth, so `⊥` is impossible. Therefore some term still has `λ ≥ 2^1024`.

That argument assumes the bound ranges over values of closed terms. `bounded_cuts.py` uses bounds whose free variable is the previous eigenvariable. `val` is not a function of syntax alone: under the assignment that the eigenvariable denotes the number built so far, `a+a` doubles, while `lam(a+a) = 2`.

`bounded()` in the script enforces only:

- the matrix is `v ≤ t ∧ B`,
- `v` is not free in `t` (no `∃v. v ≤ v+v`),
- `B` is quantifier-free or another such existential,
- no universal anywhere in the cut formula.

That permits `t` to contain outer eigenvariables. It is exactly the reading under which §7 is false.

The bound comes back when every Δ₀ bounding term is **closed**. Equivalently, for a closed end-formula: no free variable of `t` is an eigenvariable of a quantifier eliminated in the same derivation (Sazonov’s “the bound will itself never be abbreviated”). Then `val(t) ≤ λ(t)`, a witness `v ≤ t` has value ≤ `λ(t)`, and the truth argument in §7 applies. Forbidding only `v ∈ FV(t)`, which is what the script checks, does not restore it.

`reviews/grok-sazonov-1995.md` §7 still says the leaf threshold is unchanged under Δ₀ cuts and that a bounded cut does not undercut it. That paragraph is false on the reading `bounded_cuts.py` uses. `LEAN.md` does not repeat it. `QUESTIONS.md` Q4e does record the refutation. The review file itself was not revised.

---

## 3. Kernel

### 3.1 `mspt.rs` local Peano rules

Checked against `term_value` (partial `+` and `S` on an initial segment `0..cap`, strict equality/order only when both sides denote):

| Rule | Premise | Conclusion | In every `FiniteStageModel`? |
|---|---|---|---|
| `AddZero` | `E(a)` | `a + 0 = a` | Yes. `a+0` denotes iff `a` does. |
| `AddSucc` | `E(a + S(b))` | `a + S(b) = S(a+b)` | Yes. Designation of the left side forces `a`, `b`, `a+b`, and `S(a+b)` to denote, and the values agree. |
| `SuccAddR` | `E(S(a+b))` | same equation | Yes, symmetrically. `S(b)` denotes because `b+1 ≤ (a+b)+1 ≤ cap`. |
| `LeRefl` | `E(a)` | `a ≤ a` | Yes. |
| `LeStep` | `a ≤ b` and `E(S(b))` with that successor | `a ≤ S(b)` | Yes on a discrete initial segment. |
| `LeCases` | `a ≤ 0` or `a ≤ S(b)` | `a = 0`, or `a ≤ b ∨ a = S(b)` | Yes. `S(b)` denoting already forces `b` to denote. |

Sort mismatches are rejected (`s != add_sort`). I did not find an initial-segment countermodel for these six. `MSPT.md`’s costs (123 / 178 / 237 / 292 / 391 lines, zero `Ground`) were not re-executed; this pass checked the rule clauses, not the generated derivations.

Separate from those rules, `Model::truth` decides `∀x E(t)` by evaluating `t` at the top of the range and `∃x E(t)` by evaluating at `0`, citing monotonicity. For the current signature (`S`, `+`, `·`, `exp`, `ι`) definedness is downward closed in each argument, so the shortcut matches the quantifier. It is a proof obligation on the term language, not a theorem in the checker. Adding a non-monotone operator would make it unsound without a local test failing.

`Short` can be stated for an arbitrary closed `N` term, including one that does denote. That is an axiom schema, not a Peano rule. It is unsound if used for `0` in a model where `ι(0)` denotes.

### 3.2 `apparent.rs` — `Store::mp` and `Store::contradict`

Neither function can accept an unarrived or uncertified pair, for a narrow reason:

- Every node is written by `write`, which advances `clock` first. `mp` / `contradict` ask `endpoints` for `tick < clock+1`. Every stored node therefore counts as arrived. An `OccId` past the end fails `arrived` inside `id_parts`, or panics in `node` if passed straight to `operands`.
- `mp` requires `endpoints(c, clock+1) == (fact, antecedent)`. A missing certificate errors with “missing or untimely identity”. `issue` is only reached from `id_parts` (which checks both sides arrived and `at == clock+1`), `sym`, and `trans` (which copy endpoints of an existing timely certificate).
- `contradict` is `mp` plus “the consequent occurrence is `Bot`”.

`issue` itself does not check that its indices are in range. Nothing in this module calls it except the three functions above.

Residual, not an acceptance bug: `mp` returns the **existing** consequent suboccurrence (`ab[1]`) rather than a new line, and the replay then `copy`s it. The detachment act is the identity certificate plus the copy. The final-tick measurement (`final_id = clock - start` around `identify` + `contradict`) is the certificate’s ticks, not a fresh write of `⊥`. That matches the “14 ticks” story only if those ticks are what `APPARENT.md` means. I did not re-run `apparent_check`.

### 3.3 `search.rs` — what the minima do not cover

`APPARENT.md` §3 says `concrete_filter` and `Stock` certify exact minima over **all** natural-deduction refutations of the full 8-axiom theory, and that `trace` / `decorations` / `fo_complete` certify `2n+4` as the exact dag-line minimum on `{Zero0, Step0, NotTheta}` for `1 ≤ n ≤ 7`.

The enumerator’s rules are `Ax`, `Hyp`, `Lam`, `Gen`, `Mp`, `Inst`. `Types::translate` is `unreachable!` on every other tag. Conjunction, disjunction, existential, `↔`, and classical `⊥c` / `⊥E` are not in the search space. A shorter refutation that uses them is pruned by never being built. For `n = 0` the must-set is `{Zero0, NotTheta}` and a one-step MP is plausibly minimal anyway. For `n ≥ 1` the “all ND” sentence is stronger than the enumerator.

Inside the fragment the search actually runs:

- Below `2n+4` (dag) or `3n+3` (tree), `needs_cut` forces a hypothesis and a discharge, `prop` is turned on, and `concrete_filter` / the top-level `fo_complete` are skipped. Completeness rests on `trace` plus `decorations`.
- `trace` (`search.rs` around the `Ax(0)` / `Ax(1)` / `Ax(3)` match) accepts only a single countdown spine. `Op::Ax(_)` on any other axiom **returns true** (fail-open: “arithmetic skeleton needs concrete reconstruction”) and stops. The caller invokes `trace` only when the leaf mask is contained in `{0,1,3}`, so that arm is dead when the mask is honest. If the mask and the lines ever disagree, a non-spine is kept.
- `decorations` in tree mode refuses `Inst` whose immediate child is `Gen` (`if self.tree && op==Op::Inst && self.out[at].op==Op::Gen`). A normal ∀I/∀E detour can be dropped. A tree proof whose only quantifier decoration is that pattern is pruned. I did not exhibit a shorter tree refutation that needs it.
- `fo_complete` hard-codes axioms 0, 1, and 3 and panics on any other index. `formulas` sends a remaining `Hole` to `⊥` only. A hypothesis whose type is still a hole is never read as `F(t)` or an implication. That can reject a completable skeleton.
- `concrete_filter` returns `true` immediately when any line is `Hyp`, `Gen`, or `Lam`, without looking at bytes. On the byte metric `Stock::complete` is not called (`full` is true only to skip `fo_complete`). The byte gate for those proofs is `bound()`, which charges 2 bytes for an axiom or hypothesis and 3 otherwise, plus `joins * 3`. `encode_stream` is a different accountant (shared formula bytes, symbol table, step tags). `bound()` is a lower bound only if every real step costs at least that. If it overestimates, a proof whose true FNP1 length fits is pruned and a “0 unresolved” line becomes a false minimum. The reported runs were not repeated here. The attribution in `APPARENT.md` (“Robinson unification and Stock certify the byte minima”) overstates `Stock`, which the byte branch does not call.

`depths_possible` merges identical columns and searches by parity halving. I did not find a nonnegative solution it rejects, and I did not prove it complete. The `2n+4` claim depends on it inside `fo_complete`.

### 3.4 `zf_checks.rs` — `solve` and `pure_union_listing`

`solve` is Tarjan (time starts at 0 and is incremented before the index is stored, so index `0` still means unvisited) plus Kahn on the condensation. A positive-weight edge inside an SCC is rejected. Zero-weight alias cycles share one floor. Caps propagate as `max(floor, pred + w)` along cross edges. I did not find an off-by-one in that propagation. Parallel edges are counted in `incoming` and decremented once each; a multi-edge does not stall Kahn.

`pure_union_listing` builds a real tree for one fixed shape: two Kuratowski pairs of **parameters** `a1,a2` and `b1,b2`, index segment `num(1)+…+num(4)`, graph of four ordered pairs, then `∃g` of the biconditional `ZF.md` prints, then four generalizations. “Arbitrary” means arbitrary elements, not arbitrary cardinality. `ZF.md` §2 says this. `README.md`’s “union of two arbitrary finite sets” drops the cardinality.

The line counts in `ZF.md` (438 lines, `R = 160`, 9 arrows, 19,712 ticks, 114,111 valuations, caps 3 and `g = 2`) are the checker’s report format. I did not re-run `zf_check`, so those integers are unchecked here. The huge `|U| = 2^{68719476740}+3` is the ambient iterated power `j + d_ρ` with `d_r = 2^{m+1+d_{r-1}}−1` at `m = 4`, `ρ = 2`, not the number of valuations. `2^36 + 4 = 68719476740`, and `4 + (2^{2^36+4} − 1) = 2^{68719476740} + 3`. The table matches `Model::size`. It is not a measured enumeration of that many objects.

`Rule::Logic` is whatever `entails` can find. The comment in the source says the search is deliberately incomplete. Incompleteness rejects proofs; it does not by itself accept a bad one. Two behaviours that do not show up as a rejected `pure_union_listing` but are still defects of the prover:

- Equality is congruence closure on bare equations, plus reflexivity when the two sides are the same allocation. Context substitution is a separate rule (`EqualitySubst`). Fine if every `Logic` step stays inside what `entails` covers.
- Forward chaining on `A → B` keeps the implication in the context. If `A` is provable from non-implication facts and `B` does not finish the goal, the same implication fires again and the context grows by another copy of `B`. That diverges (stack overflow) rather than returning false. A `Logic` step of that shape hangs the checker instead of being rejected.

`Generalize` checks only that the matrix collates with the premise. There is no side-condition on free assumptions because the proof format has none; free variables are parameters. Range is enforced later by arrows and `solve`, then by evaluating the line under `model.assignments`. That evaluation was not re-run.

`ground_escape` in `teeth` is the actual closed-term test `RangeAudit` does not formalize: `solve` on `Arrow(num(2), 0)` yields floor `[1]`, and instantiating the one-case Carnap universal at `num(2)` is required to fail with “Ca: incomplete or extraneous instance range”.

---

## 4. Cross-document discrepancies

| Claim | Where it is said | What the artifact shows |
|---|---|---|
| Q4b (every normal ND of `⊥` has a term of size ≥ 2^1024) is mechanised | `QUESTIONS.md` status, `README.md` headline 3 | `feas_metatheorem` is cut-free LK only. `LEAN.md` says so. The review’s §7 extends the bound to Δ₀ cuts and is refuted. |
| Δ₀ cuts do not undercut `λ ≥ 2^1024` | `reviews/grok-sazonov-1995.md` §7, still in the tree | `bounded_cuts.py` run: closed `⊥`, `λ = 1026`, 1,024 existential detours whose bounds mention the previous eigenvariable. |
| `RangeAudit` verifies closed-term `groundEscape` and sequential vs parallel reuse | `LEAN.md`, `reviews/README.md`, critique §6 | `groundEscape` is `(∀ n ≤ 0, n = 0) ∧ 1 ≤ 1 ∧ 1 ≠ 0`. Parallel weight 1 is not a theorem there. The Rust tooth is the real escape check. |
| `parikh_22a/b` mechanise repaired 2.2a for derivations in `T₁` | `QUESTIONS.md` Q3b status, `README.md` “settles the four core questions” | Theorems take an `Elimination` trace as a hypothesis. `LEAN.md` excludes the translation from a proof. |
| “Constructive” diagram completeness | `README.md` | `Ground.solve` is constructive. `lpt_completeness` uses classical contradiction. |
| Exact minima over all ND refutations, byte minima via `Stock` | `APPARENT.md` §3 | Search omits `∧`, `∨`, `∃`, `↔`, `⊥c`. Byte branch does not call `Stock`. `concrete_filter` ignores proofs that contain `Hyp` / `Gen` / `Lam`. |
| Pure union of two arbitrary finite sets, 438 lines, 19,712 ticks, 114,111 valuations | `README.md` headline 4 | The proof is two pairs, four parameters (`ZF.md` is precise). The integers were not re-run. `|U| = 2^{68719476740}+3` is the ambient power, consistently computed, not a count of visited objects. |

`CALCULUS.md`’s one-sentence summary of `mspt_graded_sound`, `lpt_completeness`, and `t1_analogue_consistent` matches the Lean statements (closed quantifier-free instantiated sequents; consistency under `m_K + max w`). `HORSESHIT.md` and `STEP.md` were not the carriers of these particular overclaims; the critique file already flags older wording in both, and this pass did not re-litigate Wave 1.

---

## 5. What was not done

- `lake build` / `leanchecker` were not run, so the audit does not re-establish that the Lean files typecheck at 4.36.0. The findings above are about statements and proof structure as read.
- `cargo` was not run (disk). Rule soundness and search completeness were read, not executed. The Peano clauses have no countermodel that I could see on paper; the generated 123-line derivations were not replayed.
- `apparent_check` and `zf_check` were not replayed. Tick counts, the 438-line report, and the 114,111 valuations stand as documentation until someone runs the binaries.
- `depths_possible` was not proved complete or given a separating system of equations.
