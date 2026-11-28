> **Attribution:** `FEAS_0` axiomatization, normal natural-deduction + cut-free LK derivations of Sazonov 1995 Facts 3, 4, and 5, and `Q4a`–`Q4d` analysis by **Grok**, Wave 1 (2026-11-28). §7 (`Q4e`) was rewritten in Wave 2: Grok’s original §7 claimed the leaf threshold survives `Δ_0` cuts, which the derivations of **GPT-6.2 Astra** ([`sazonov/bounded_cuts.py`](sazonov/bounded_cuts.py)) and **Devin** ([`devin-wave2-audit.md`](devin-wave2-audit.md); scripted and extended to the square-root family in [`sazonov/closed_bound_cut.py`](sazonov/closed_bound_cut.py) by **Claude**) refute. Companion checker and derivations: [`sazonov/`](sazonov/).

# Sazonov 1995: FEAS₀, Fact 3, and the normal-term bounds

This note pins a finite FEAS₀, gives the normal derivations of Facts 3, 4 and 5, and states the exact term-size thresholds for a normal proof of ⊥ and of M(ν(n)). Every derivation named below was checked by `check_feas.py` in this directory: Prawitz normality for classical natural deduction, and a cut-free sequent calculus for the same proofs. The integers are those written to `results.json` by that run (exit 0).

The language is {0, 1, +, ⌊log₂⌋, =, ≤}, with one extra unary symbol f used only in Fact 3. Negation and strict order are abbreviations, not primitives:

- ¬A is A → ⊥
- s < t is (s ≤ t) ∧ ¬(s = t), and ¬(s = t) is (s = t) → ⊥

Numerals and powers are ordinary terms, not new symbols. ν(0) = 0 and ν(n+1) = ν(n)+1, associated to the left. u(0) = 1 and u(k+1) = u(k)+u(k), so the value of u(k) is 2^k. M(x) is ∃y (y ≠ 0 ∧ x ≤ ⌊log₂⌋ y). S(x) is ∃y (x ≤ ⌊log₂⌋⌊log₂⌋ y). The bound variable is y in both.

## 1. Term size and normality

Sazonov’s term size (author text, lines 567–570) is the maximum, over term occurrences in the proof, of the number of symbols in that occurrence. Abbreviations of formulas and of proofs are allowed. Abbreviations of terms are not. Sharing a term in the proof DAG does not shrink this number: the size is the size of the term as written.

Three readings of “number of symbols” are tracked separately. For a constant or a variable the three agree and equal 1.

| | sum t+s | ⌊log₂⌋ t and f(t) |
|---|---|---|
| λ, leaf count | λ(t)+λ(s) | λ(t) |
| α, AST nodes | α(t)+α(s)+1 | α(t)+1 |
| π, parenthesised infix | π(t)+π(s)+3 | π(t)+3 |

Under π the symbols of (t+s) are the symbols of t, the symbols of s, and the three characters `(`, `+`, `)`. The symbols of log(t) are `l`, `o`, `g` counted as one operator together with the two parentheses, hence +3, matching the checker. The same +3 is used for f(t).

Closed forms used everywhere below, for n ≥ 0 and k ≥ 0:

- λ(ν(n)) = n+1, α(ν(n)) = 1+2n, π(ν(n)) = 1+4n
- λ(u(k)) = 2^k, α(u(k)) = 2^{k+1}−1, π(u(k)) = 4·2^k−3
- λ(f^k(1)) = 1, α(f^k(1)) = 1+k, π(f^k(1)) = 1+3k
- two logarithms add 0 to λ, 2 to α, and 6 to π

In the pure language, without f, the value of a closed term is at most its leaf count: each leaf is 0 or 1, addition adds values, and ⌊log₂⌋ does not raise the value. So val(t) ≤ λ(t). Equality holds for every term built from 1 by addition alone, in particular for u(k).

A classical natural deduction is normal when no major premise of an elimination is the conclusion of the matching introduction, walking back through the minor premise of ∃E (Prawitz’s maximal segments). The elimination rules are ∧E, →E, ∀E and ∃E. The introduction rules are ∧I, →I, ∀I and ∃I. Equality rules — reflexivity, symmetry, transitivity, congruence for + and for ⌊log₂⌋ and for f, replacement in either side of ≤ or of =, and replacement in the left side of a negated equation — are neutral. They are neither introductions nor eliminations, so a congruence step is not an I-then-E detour. ⊥c may conclude a complex formula. It is illegal only when that conclusion is then the major premise of an elimination. The checker rejects a deliberate →I followed immediately by →E, with the message `maximal segment at impE fed by impI`.

The sequent calculus is Gentzen’s LK without cut: set sequents, explicit weakening, atomic initial sequents, and the same equality rules as non-logical right rules. The one classical rule that is not an intuitionistic left or right rule is

```
Γ, ¬A ⇒ ⊥
--------- raa
Γ ⇒ A
```

which is the sequent form of ⊥c. It does not cut. The translator turns elimination spines that begin at an axiom or a hypothesis into left rules, so an implication elimination becomes →L against that axiom or hypothesis, not a cut on the implication. For each derivation below, the end-sequent has the theorem alone on the right and, on the left, exactly the axiom formulas that occur as leaves.

Two counts of length are reported. DAG lines are distinct inference nodes. Tree nodes unfold the same DAG, counting a shared child once for each incoming edge. Sazonov’s own length convention is the term-size maximum, not either of these.

## 2. Q4a. The fourteen axioms of FEAS₀

FEAS₀ is the following fourteen sentences. Each is closed and universal (the two logarithmic equations are quantifier-free, which is the degenerate case). Each is true in the standard model ℕ, with ⌊log₂⌋ 0 defined to be 0. FEAS is FEAS₀ plus the Main Axiom. Fact 3 adds one further axiom, F_DBL, which is not part of FEAS₀.

| name | axiom |
|---|---|
| LOG_0 | ⌊log₂⌋ 0 = 0 |
| LOG_1 | ⌊log₂⌋ 1 = 0 |
| LE_REFL | ∀x (x ≤ x) |
| LE_TRANS | ∀x∀y∀z (x ≤ y ∧ y ≤ z → x ≤ z) |
| ANTISYM | ∀x∀y (x ≤ y ∧ y ≤ x → x = y) |
| DOUB | ∀x∀y (y ≠ 0 ∧ x ≤ ⌊log₂⌋ y → x+1 ≤ ⌊log₂⌋(y+y)) |
| NZ_DBL | ∀y (y ≠ 0 → y+y ≠ 0) |
| LOG_MONO | ∀x∀y (x ≤ y → ⌊log₂⌋ x ≤ ⌊log₂⌋ y) |
| LOG_LE | ∀x (⌊log₂⌋ x ≤ x) |
| SUCC_LE | ∀x (x ≤ x+1) |
| SUCC_NZ | ∀x (x+1 ≠ 0) |
| ADD_ZERO_R | ∀x (x+0 = x) |
| ADD_ZERO_L | ∀x (0+x = x) |
| ADD_SUCC | ∀x∀y (x+(y+1) = (x+y)+1) |

The paper’s examples are among these: ⌊log₂⌋ 1 = 0, ⌊log₂⌋ 0 = 0, and the doubling inequality. The paper’s chained sentence ∀x (x ≠ x+1 ≠ 0) is not taken as one axiom. What is used is SUCC_NZ. There is no axiom ∀x (x ≠ x+1). The sentence 1 ≠ 0 is not an axiom either. It is derived, and the derivation is neutral:

1. SUCC_NZ at 0 gives (0+1 = 0) → ⊥.
2. ADD_ZERO_L at 1 gives 0+1 = 1.
3. The negated-equation congruence replaces the left term and gives (1 = 0) → ⊥.

ADD_ZERO_L is not available from ADD_ZERO_R and ADD_SUCC without induction. This is the same gap as in Robinson arithmetic. The identification u(0) = 1 = 0+1 uses it, and so does 1 ≠ 0. Every one of the fourteen names occurs as a leaf in Fact 4 or Fact 5. The checker’s union of those axiom sets, with MAIN removed, is exactly this list. That shows each sentence is used. It does not show that none is derivable from the others.

### Truth in ℕ

LOG_0 and LOG_1 are the definition of ⌊log₂⌋ on {0, 1}.

LE_REFL, LE_TRANS and ANTISYM are reflexivity, transitivity and antisymmetry of the standard order.

SUCC_LE and SUCC_NZ are x ≤ x+1 and x+1 ≠ 0.

ADD_ZERO_R, ADD_ZERO_L and ADD_SUCC are the recursion equations for addition. ADD_SUCC is the associative law for a single successor, x+(y+1) = (x+y)+1.

NZ_DBL: if y ≥ 1 then y+y ≥ 2, so y+y ≠ 0.

LOG_LE: ⌊log₂⌋ 0 = 0. For y ≥ 1, ⌊log₂⌋ y ≤ y holds because 2^y > y.

LOG_MONO: if x ≤ y then ⌊log₂⌋ x ≤ ⌊log₂⌋ y.

DOUB: y ≥ 1 and x ≤ ⌊log₂⌋ y give 2^x ≤ y, hence 2^{x+1} ≤ y+y, hence x+1 ≤ ⌊log₂⌋(y+y).

The checker also evaluated every matrix on a box: one point for the two closed equations, {0,…,499} for each one-quantifier axiom (500 points), {0,…,119}² for each two-quantifier axiom (14 400 points), and {0,…,39}³ for LE_TRANS (64 000 points). No point failed. The box is a finite check. The argument that each axiom is true for every standard tuple is the induction above.

### The Main Axiom

The Main Axiom of the paper is

∀y (⌊log₂⌋⌊log₂⌋ y < ν(10)).

It is not part of FEAS₀. It is false in ℕ. For y > 0 one has ⌊log₂⌋⌊log₂⌋ y < 10 if and only if ⌊log₂⌋ y < 2^{10} = 1024 if and only if y < 2^{1024}. The edges, checked directly from `bit_length`:

- ⌊log₂⌋⌊log₂⌋(2^{1024}−1) = ⌊log₂⌋ 1023 = 9 < 10
- ⌊log₂⌋⌊log₂⌋(2^{1024}) = ⌊log₂⌋ 1024 = 10

so the axiom holds at 2^{1024}−1 and fails at 2^{1024}. For a parameter c the same sentence with ν(c) in place of ν(10) fails exactly on y ≥ 2^{2^c}. The case c = 0 is degenerate: the bound 0 fails for every y.

### The nine derivations of Fact 4, and Fact 5

Each line is a closed normal natural deduction from FEAS, and a cut-free sequent proof of the same end-sequent. “axioms” counts distinct FEAS₀ names plus MAIN where it is used. “LK lines” is the size of the sequent proof this translation writes, with weakenings applied in the order in which their formulas were first built; it is a property of the translation, not a minimum.

| theorem | DAG | tree | λ | α | π | axiom names | LK lines | raa |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| S(0) | 8 | 8 | 1 | 3 | 7 | 3 | 14 | 0 |
| ¬S(ν(10)) | 15 | 17 | 11 | 21 | 41 | 2 | 28 | 0 |
| ∃x (S(x) ∧ ¬S(x+1)) | 73 | 84 | 11 | 21 | 41 | 5 | 221 | 10 |
| M(0) | 11 | 11 | 2 | 3 | 5 | 4 | 27 | 0 |
| ¬M(u(10)) | 95 | 267 | 1024 | 2048 | 4096 | 10 | 367 | 0 |
| ∀x (M(x) → M(x+1)) | 15 | 16 | 2 | 4 | 8 | 2 | 37 | 0 |
| ∀a∀b (a ≤ b → (S(b) → S(a))) | 15 | 15 | 1 | 3 | 7 | 1 | 22 | 0 |
| ∀a∀b (a ≤ b → (M(b) → M(a))) | 18 | 19 | 1 | 2 | 4 | 1 | 33 | 0 |
| ∀x (S(x) → M(x)) | 31 | 33 | 2 | 4 | 8 | 5 | 76 | 0 |
| Fact 5, ¬∀x (M(x) → M(x+1)) | 5259 | 41235 | 1026 | 2051 | 4101 | 12 | 24009 | 0 |

S(0). The witness is 1. LOG_1 and LOG_0 give ⌊log₂⌋⌊log₂⌋ 1 = 0, and LE_REFL plus a left replacement give 0 ≤ ⌊log₂⌋⌊log₂⌋ 1.

¬S(ν(10)). Assume S(ν(10)), open the witness y, and put the assumption ν(10) ≤ ⌊log₂⌋⌊log₂⌋ y against the Main Axiom at the same y. Antisymmetry on the two inequalities yields ν(10) = ⌊log₂⌋⌊log₂⌋ y, which the strict half of `<` refuses. The eigenvariable is discharged by ∃E. The largest term is ν(10), of leaf count 11.

The threshold ∃x (S(x) ∧ ¬S(x+1)). This is the classical chain printed in the paper for n = 0,…,8. Under the assumption ¬∃x (S(x) ∧ ¬S(x+1)), the derivation S(ν(n)) together with an assumption ¬S(ν(n+1)) builds the existential, contradicts the outer assumption, and ⊥c concludes S(ν(n+1)). Nine such steps go from S(0) to S(ν(9)). Then S(ν(9)) ∧ ¬S(ν(10)) is the witness, and a last ⊥c discharges the outer assumption. The ⊥c conclusions are the formulas S(ν(n+1)) and the final existential. None of them is the major premise of an elimination, which is why the derivation is normal. The sequent translation uses `raa` exactly ten times: the nine intermediate steps and the final discharge. No witness for S(ν(9)) is written. Such a witness would be a term of value at least 2^{512}.

M(0). The witness is 1. The conjunct 0 ≤ ⌊log₂⌋ 1 is LOG_1 and LE_REFL. The conjunct 1 ≠ 0 is the three-line derivation above, whose largest term is 0+1. That is why the sizes are λ = 2, α = 3, π = 5, rather than the sizes of the witness term 1.

¬M(u(10)). Assume a witness y of M(u(10)), so u(10) ≤ ⌊log₂⌋ y and y ≠ 0. Ten uses of DOUB give ν(10) ≤ ⌊log₂⌋ u(10). Monotonicity of ⌊log₂⌋ and LE_TRANS push this to ν(10) ≤ ⌊log₂⌋⌊log₂⌋ y, against the Main Axiom. The largest term is u(10) itself: value 1024, leaf count 1024, AST size 2047 for the power and 2048 once one logarithm is written, parenthesised size 4096. This is the numeral 1024, not the later threshold 2^{1024}.

∀x (M(x) → M(x+1)). From a witness y of M(x), DOUB gives x+1 ≤ ⌊log₂⌋(y+y) and NZ_DBL gives y+y ≠ 0. The new witness is the term y+y. Implication and the universal quantifier are introduced afterwards and are not eliminated. This is the derivation the paper prints, and it is why the 1024-step modus ponens chain of the *closed* successor theorem is not a normal proof of M(ν(1024)).

Downward closure of S and of M is LE_TRANS on the witness inequality, inside ∃E. The passage from S to M uses the witness y+1: LOG_LE and LOG_MONO and SUCC_LE give ⌊log₂⌋⌊log₂⌋ y ≤ ⌊log₂⌋(y+1), and SUCC_NZ gives y+1 ≠ 0.

Fact 5. Assume H, that is ∀x (M(x) → M(x+1)). Start from the closed proof of M(0). For each k from 0 through 1023, instantiate H at ν(k) by ∀E and apply →E. The implication used as the major premise is an instance of the open hypothesis H. It is not the conclusion of →I, so each of the 1024 eliminations is normal. The result is M(ν(1024)) under H. Open that witness and refute it by the same arithmetic as ¬M(u(10)), after rewriting ⌊log₂⌋ u(10) to ⌊log₂⌋ ν(1024) along the equation u(10) = ν(1024). That equation is ADD_SUCC, ADD_ZERO_L and ADD_ZERO_R only. Discharge H by →I. The refutation of M(ν(1024)) is inlined under the existential elimination. It is not proved as a closed negation and then eliminated, which would be a detour if that negation had been introduced.

The largest term in Fact 5 is ν(512)+ν(512), value 1024. It arises inside u(10) = ν(1024) when the two halves are added. Its sizes are λ = 1026, α = 2051, π = 4101, and it realises all three maxima of the derivation. There are two occurrences of that size.

Facts 4 and 5 together give a normal proof of A and a normal proof of ¬A, for A equal to ∀x (M(x) → M(x+1)). Neither derivation is a derivation of ⊥. The rule that would pass from A and ¬A to ⊥ is an implication elimination whose major premise is a negation, and the negation in Fact 5 was introduced by →I. That step is the detour the normality condition forbids. Design 2 of `DESIGNS.md` is this pair of judgements: both A and ¬A are theorems at a small term-size bound, and ⊥ becomes a theorem only when a term of 2^{1024} symbols is admitted.

## 3. Q2c. Fact 3, the explicit normal derivation

Extend the language by a unary symbol f and add the axiom

F_DBL: ∀z (f(z) = z+z).

The derivation of ⊥ has three blocks.

Non-zero tower. f^0(1) ≠ 0 is the derived 1 ≠ 0. If f^k(1) ≠ 0, NZ_DBL gives f^k(1)+f^k(1) ≠ 0. F_DBL says f(f^k(1)) = f^k(1)+f^k(1). Symmetry puts the sum on the left of the equation, and the negated-equation congruence replaces that left term. The conclusion is f^{k+1}(1) ≠ 0. The congruence is a neutral rule. The implication eliminated along the way is the instance of NZ_DBL, which is ∀E of an axiom, not the conclusion of →I.

Logarithmic tower. 0 ≤ ⌊log₂⌋ 1 is the same lemma as in M(0). DOUB at ν(k) and f^k(1) gives ν(k+1) ≤ ⌊log₂⌋(f^k(1)+f^k(1)). Logarithm congruence along the symmetric doubling equation rewrites the right-hand side to ⌊log₂⌋ f^{k+1}(1). Again the major premise of →E is the DOUB instance, and the congruence is not an elimination.

Contradiction with the Main Axiom. The tower at 1024 gives ν(1024) ≤ ⌊log₂⌋ f^{1024}(1). The arithmetic lemma u(10) = ν(1024), together with ν(10) ≤ ⌊log₂⌋ u(10), gives ν(10) ≤ ⌊log₂⌋ ν(1024). Monotonicity and LE_TRANS produce ν(10) ≤ ⌊log₂⌋⌊log₂⌋ f^{1024}(1). The Main Axiom at f^{1024}(1) says the opposite strict inequality. Antisymmetry, symmetry, and one →E give ⊥.

No universal quantifier is introduced. No implication is introduced and then eliminated. The checker reports no maximal segment.

Measured size of this derivation:

| | |
|---|---:|
| DAG lines | 14452 |
| tree nodes | 3719944 |
| λ | 1026 |
| α | 2051 |
| π | 6146 |
| axiom formulas on the cut-free end-sequent | 13 |
| LK lines | 54679 |
| raa | 0 |

The leaf maximum and the AST maximum are realised by ν(512)+ν(512), value 1024, with λ = 1026 and α = 2051. Two terms in the derivation have that size. The parenthesised maximum is realised by one term, ⌊log₂⌋(f^{1023}(1)+f^{1023}(1)), with π = 6146, λ = 2 and α = 2050. It is the intermediate right-hand side of DOUB, before logarithm congruence rewrites it to ⌊log₂⌋ f^{1024}(1). The tower term itself is smaller on every parenthesised count: π(f^{1024}(1)) = 3073 and π(⌊log₂⌋⌊log₂⌋ f^{1024}(1)) = 3079.

These three numbers are the sizes of this derivation. They are not the minimum over all normal derivations of ⊥ from FEAS+F_DBL. Any such derivation must contain a term of value at least 2^{1024}, because that is where the Main Axiom fails, and with f the cheapest such term is f^{1024}(1). The instance of the Main Axiom writes two logarithms around it, so every normal proof has a term of AST size at least α(⌊log₂⌋⌊log₂⌋ f^{1024}(1)) = 1027 and parenthesised size at least 3079, while the leaf count can be 1. The derivation above is larger because it also builds the unary numeral ν(1024) and identifies it with u(10), in order to connect the constant 10 in the Main Axiom to the height of the tower.

## 4. Q4b. The exact minimum term size of a normal proof of ⊥

Let FEAS be FEAS₀ plus ∀y (⌊log₂⌋⌊log₂⌋ y < ν(10)). In a normal classical deduction of ⊥ from these universal axioms, Herbrand’s form as stated by Sazonov (text lines 540–550) applies. ⊥ is the quantifier-free case of an existential conclusion. The deduction reconstructs to a quantifier-free normal deduction of ⊥ from closed instances of the axioms, and the reconstructed deduction uses only terms that already occur. Ordinary soundness of predicate logic does not give this. A normal proof of ¬M(u(10)) uses the Main Axiom at an eigenvariable and never writes a term of value 2^{1024}. Its largest leaf count is 1024, the value of u(10), as the table in §2 records. The large closed term is forced when the conclusion is ⊥, or more generally when every small closed instance of the matrix is true and the existential (or the double negation of an existential, or a quantifier-free sentence) is being proved.

Among the closed instances, every instance of a FEAS₀ axiom is true in ℕ at every standard value. The Main Axiom instance at a closed term t is false if and only if val(t) ≥ 2^{1024}. Therefore some term already in the proof has value at least 2^{1024}.

No term of the pure language attains that value more cheaply than a pure sum of 2^{1024} ones:

- λ(t) ≥ val(t), so λ ≥ 2^{1024}, with equality for u(1024).
- α(t+s) = α(t)+α(s)+1 and α(1) = 1, so α(t) ≥ 2·val(t)−1 on sums of ones, with equality for u(1024), where α = 2^{1025}−1. A logarithm raises α by 1 and does not raise the value, so it is never a cheaper way to reach a large value.
- π(t+s) = π(t)+π(s)+3 and π(1) = 1, so a binary sum of v ones has π = 4v−3. Thus π(u(1024)) = 4·2^{1024}−3, and a logarithm only adds 3.

The false instance is the formula ⌊log₂⌋⌊log₂⌋ t < ν(10). Once t occurs as the instance, the terms ⌊log₂⌋ t and ⌊log₂⌋⌊log₂⌋ t occur as well. Two logarithms do not change λ, and they add 2 to α and 6 to π. The minima for a normal proof of ⊥ are therefore

| | exact minimum | realised by |
|---|---:|---|
| λ | 2^{1024} | u(1024), equally ⌊log₂⌋ u(1024) and ⌊log₂⌋⌊log₂⌋ u(1024) |
| α | 2^{1025}+1 | ⌊log₂⌋⌊log₂⌋ u(1024) |
| π | 4·2^{1024}+3 | ⌊log₂⌋⌊log₂⌋ u(1024) |

The bound is not 2^{1024}−1. At that value the double logarithm is 9, and the Main Axiom instance is true.

One derivation meets all three bounds at once. Instantiate the logarithmic tower ν(2^{10}) ≤ ⌊log₂⌋ u(2^{10}) by 1024 uses of DOUB, rewrite ν(10) ≤ ⌊log₂⌋ u(10) across u(10) = ν(1024), and contradict the Main Axiom at u(1024). The checker built this derivation for the Main Axiom with bound c ∈ {1, 2, 3, 10}, where the critical value is 2^{2^c} and the height of the tower is 2^c. The asserted sizes are λ = 2^{2^c}, α = 2^{2^c+1}+1, π = 4·2^{2^c}+3, with exactly 2^c distinct DOUB instances. All four assertions held.

| c | critical value | DAG | tree | λ | α | π | DOUB instances |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 55 | 82 | 4 | 9 | 19 | 2 |
| 2 | 16 | 77 | 162 | 16 | 33 | 67 | 4 |
| 3 | 256 | 117 | 360 | 256 | 513 | 1027 | 8 |
| 10 | 2^{1024} | 9289 | 1619720 | 2^{1024} | 2^{1025}+1 | 4·2^{1024}+3 | 1024 |

For c = 10 the λ-maximum is shared by u(1024), its logarithm and its double logarithm. The α-maximum and the π-maximum are the double logarithm alone, whose value is 10. The DAG line count 9289 is the size of this particular proof. The sharp line lower bound proved in §5 is the DOUB count 1024, which this proof meets.

## 5. Q4c. Normal proofs of M(ν(n))

The witness derivation of M(ν(n)), for n ≥ 1, is the tower ν(n) ≤ ⌊log₂⌋ u(n) together with u(n) ≠ 0, packaged by ∃I. The largest term is ⌊log₂⌋ u(n). The checker measured:

| n | DAG | tree | λ | α | π | DOUB instances |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 11 | 11 | 2 | 3 | 5 | 0 |
| 1 | 19 | 24 | 2 | 4 | 8 | 1 |
| 2 | 25 | 40 | 4 | 8 | 16 | 2 |
| 5 | 43 | 106 | 32 | 64 | 128 | 5 |
| 10 | 73 | 276 | 1024 | 2048 | 4096 | 10 |

For n ≥ 1 the sizes are λ = 2^n, α = 2^{n+1}, π = 4·2^n, and the DOUB count is n. The construction is uniform in n, so the same equalities hold for every n ≥ 1, including n = 50 and n = 1024. Only the five rows above were executed.

These are minima, for the following reasons.

The end-formula M(ν(n)) contains the numeral ν(n), so every proof satisfies λ ≥ n+1, α ≥ 1+2n and π ≥ 1+4n.

If a normal proof contains no term of value ≥ 2^{1024}, then every closed instance of every axiom it uses is true in ℕ. Herbrand’s form supplies a witness term already in the proof whose matrix is true, so that term has value at least 2^n. The cheapest such term is u(n), and the matrix writes one logarithm around it. Hence λ ≥ 2^n, α ≥ 2^{n+1} and π ≥ 4·2^n.

If a normal proof does contain a term of value ≥ 2^{1024}, the bounds of §4 apply instead: λ ≥ 2^{1024}, α ≥ 2^{1025}+1 and π ≥ 4·2^{1024}+3. One such proof is ex falso from the ⊥ derivation of §4. The checker applied ⊥E to that derivation and concluded M(ν(1025)). The result is closed and normal, with DAG 9290, tree 1 619 721, twelve axiom names, and exactly the three ⊥ thresholds. ⊥E concludes the existential and is not the major premise of a further elimination.

Taking the cheaper branch, and remembering the numeral in the end-formula:

- For n = 0 the witness 1 has leaf count 1, but 1 ≠ 0 is not an axiom. Every instance of SUCC_NZ contains a term t+1, and the smallest is 0+1, with λ = 2, α = 3, π = 5. The axioms that do not mention + do not prove 1 ≠ 0: they hold when the constant 1 is read as 0. The measured proof of M(0) meets 2, 3 and 5.
- For 1 ≤ n ≤ 1024 the witness is cheaper than ex falso. The minimum is λ = 2^n, α = 2^{n+1}, π = 4·2^n. (For these n the numeral is smaller than the witness term.) The measured proofs meet it.
- For n > 1024 ex falso is cheaper than the witness. The minimum is λ = max(n+1, 2^{1024}), α = max(1+2n, 2^{1025}+1), π = max(1+4n, 4·2^{1024}+3). Up through n = 2^{1024}−1 the three ⊥ thresholds are the minimum. Beyond that, the numeral ν(n) is the largest term.

Line count is a different bound. Sazonov’s remark that M(50) will never be normally proved is a remark about terms: abbreviations of formulas and of proofs are allowed, and abbreviations of terms are not. A normal proof of M(ν(50)) has 50 DOUB instances and leaf count 2^{50}. It does not need 2^{50} lines. The witness derivation has 6n+13 DAG lines for n ≥ 1 (19, 25, 43, 73 at n = 1, 2, 5, 10). That expression is the size of this derivation, not a proved minimum.

What is sharp is the number of DOUB instances. DOUB is the only axiom whose conclusion raises a numeral lower bound on a logarithm, and it raises the numeral by exactly one. LE_TRANS, logarithm monotonicity and equality replacement preserve a lower bound already proved. LOG_LE and SUCC_LE point the other way. A derivation of ν(n) ≤ ⌊log₂⌋ t from FEAS₀ therefore contains at least n distinct DOUB instances. The witness proofs meet this count. A derivation of ⊥ contains at least 1024, because it must prove ν(1024) ≤ ⌊log₂⌋ t for t = u(1024) before the double logarithm can reach ν(10). The ⊥ proofs meet that count. For M(ν(n)) with n ≤ 1024 the witness route uses n instances and the ex-falso route uses 1024, so the lower bound on the DOUB count is n. For n > 1024 the term-minimal route is ex falso and the DOUB lower bound is 1024.

## 6. Q4d. The direction ⊢⁰_f A ⇒ ⊢^n_f A

Section 5 of the paper introduces NK′, then NK⁰. Strong quantifiers ∀, ∃ keep both introduction and elimination. Weak quantifiers ∀′, ∃′ have introduction and no elimination. After a derivation in the extended calculus, every weak quantifier is rewritten back to an ordinary quantifier; the resulting figure is an NK⁰ derivation. The point of the split is that a quantifier which is introduced is not eliminated, so a quantifier rule is not being used as a term abbreviation.

The displayed equivalence (1) on that page is

Γ ⊢⁰_f A  if and only if  Γ ⊢^n_f A,

with the same feasible term-size bound on both sides. The direction ⊢^n_f ⇒ ⊢⁰_f is the one the paper treats as immediate from the definition: NK⁰ generalises normal natural deduction, by reading every connective of a normal derivation as strong or weak according to the rules that actually use it. The direction ⊢⁰_f ⇒ ⊢^n_f is the normalisation of an NK′ derivation. The paper says that detour conversions, permutation conversions, immediate simplifications and ⊥c-conversions preserve term size, and that ∀-conversions and ∃-conversions do not arise because of the split. Footnote 11 says the ⊥c-conversions are “to be defined appropriately”; Prawitz 1965 and Troelstra–van Dalen do not give them. That is the half that was left open. Both directions may increase the number of lines. Neither increases the maximum term size. Term size is a maximum over occurrences, so copying a subderivation does not raise it.

The missing ⊥c-conversions are these. In each of them every term on the right already occurs on the left.

Conjunction. A ⊥c inference of A ∧ B, from a subderivation of ⊥ under ¬(A ∧ B), is replaced by ∧I of two smaller ⊥c inferences. From ¬A one builds ¬(A ∧ B) by ∧E and →I, using only the terms already in A and in B; the old subderivation then yields ⊥, and ⊥c concludes A. The same figure with ¬B concludes B.

Implication. A ⊥c inference of A → B is replaced by →I of a ⊥c inference of B. From ¬B and the assumption A one builds ¬(A → B) by →E and →I. The old subderivation yields ⊥, and ⊥c concludes B. Discharging A gives A → B.

Falsity and atoms. ⊥c of ⊥ is a detour against the subderivation that already ends in ⊥, and it is deleted. ⊥c of an atom is already a normal place to stop, unless that atom is the major premise of an elimination. Atoms are not major premises of ∧E, →E, ∀E or ∃E. Equality rules are not those eliminations.

Permutation. If a ⊥c inference of A is the major premise of a propositional elimination, the elimination is moved above ⊥c, so that ⊥c concludes the minor conclusion instead. The terms are unchanged. The checker’s normality condition is exactly the statement that this permutation still has work to do.

Immediate simplification. If the assumption ¬A is not open in the subderivation, that subderivation is already a derivation of ⊥, and ⊥E concludes A. No term is added.

Strong quantifiers. In NK′ the classical falsity rule is forbidden from concluding a strong quantifier. There is no conversion to define for that case. The restriction is what keeps a ⊥c inference of ∀x A from being reduced by ∀E at a large term.

Weak quantifiers. A weak quantifier has no elimination rule, so a ⊥c inference of ∀′x A or of ∃′x A is never the major premise of an elimination. It is left as it stands. Rewriting it by a weak introduction at a fresh eigenvariable would use a variable, which has size 1, and would not raise the maximum. It is not required for normality, and it is not the reduction that instantiates the quantifier at a compound term.

With these clauses, normalisation of an NK′ derivation introduces no term that was not already present. The maximum term size is unchanged. That is the direction ⊢⁰_f ⇒ ⊢^n_f.

The converse direction, postponed in the paper, is the splitting. In a normal derivation each occurrence of a connective is used either as an introduction or as an elimination or as neither, and the occurrence is labelled strong or weak accordingly. Labelling does not change terms. A ⊥c conclusion that happens to be a strong quantifier cannot occur in a normal derivation under the side condition above; if a normal derivation concludes a quantifier by ⊥c, the label is the weak one, which the side condition permits. So both directions of (1) preserve the maximum term size exactly.

## 7. Q4e. Bounded cuts and bounded induction

Section 6 of the paper proposes a liberalisation: a failure of normality, or a cut formula, may contain only bounded quantifiers, and a bounded induction axiom may be added. The question is what becomes of the Main Axiom’s bound. The paper motivates the proposal by a bound that “will be never abbreviated in a proof” and then states it for formulas with bounded quantifiers. Those are two different conditions. Bounded-quantifier syntax does not preserve the 2^{1024} threshold. Neither do closed bounds. Both failures are checked derivations.

The language is still {0, 1, +, ⌊log₂⌋}. For a closed term, val(t) ≤ λ(t). For an open term the value depends on the assignment and is not bounded by the leaf count: a+a has two leaves and twice the value of a.

**Bounds that mention an earlier eigenvariable: λ = 1026 suffices.** Take “bounded existential” to mean ∃v (v ≤ t ∧ B) with v not free in t and B quantifier-free or again of that form. This is ordinary Δ₀ syntax; the test v ∉ FV(t) rules out only self-reference. Write Q_i(v) for v ≠ 0 ∧ ν(i) ≤ ⌊log₂⌋ v. From Q_i(a), DOUB and NZ_DBL prove Q_{i+1}(a+a), and LE_REFL gives a+a ≤ a+a, so ∃v (v ≤ a+a ∧ Q_{i+1}(v)) is introduced at the witness a+a and at once eliminated at a fresh eigenvariable, which takes the place of a. Starting from the closed witness 1 and repeating 1,024 times gives ν(1024) ≤ ⌊log₂⌋ w for an eigenvariable w, and the Main Axiom at w is contradicted exactly as in §4. `sazonov/bounded_cuts.py` (GPT-6.2 Astra) builds this derivation and `feaslib.check_nd` accepts it:

| | |
|---|---:|
| end formula | closed ⊥ from FEAS₀ + MAIN |
| DAG nodes | 16,505 |
| detours on a bounded existential | 1,024 |
| other detours | 1, on a quantifier-free conjunction |
| largest term, λ / α / π | 1026 / 2051 / 4101 |

The largest term is not produced by the cuts. Every cut term a+a has two leaves. The maximum is ν(512)+ν(512), inside the lemma ν(10) ≤ ⌊log₂⌋ ν(1024) that §4 and Fact 5 also use. So with syntactically bounded cuts the Main Axiom is refuted with no term larger than those of Fact 5. 1,026 is the size of this derivation’s largest term, not a minimum.

**Closed bounds: one cut reaches the square root.** Requiring every cut bound to be a closed term of the original language, written out in full, does not restore the threshold either. Let h = 1024 and 1 ≤ d ≤ h. Derive Q_{h−d}(u(h−d)) without cuts, as in §4. Introduce ∃w (w ≤ u(h−d) ∧ Q_{h−d}(w)) and eliminate it at the eigenvariable w. Double w itself d times: D_0 = w, D_{j+1} = D_j + D_j, so D_d has 2^d leaves, all of them w, and DOUB d times gives ν(h) ≤ ⌊log₂⌋ D_d. The Main Axiom is instantiated at D_d. The derivation has one detour, its bound u(h−d) is closed, and its largest term has max(2^{h−d}, 2^d) leaves:

- d = 1: 2^{1023} leaves, half the cut-free threshold. This is the construction in `reviews/devin-wave2-audit.md`.
- d = 512: 2^{512} leaves, the square root of the cut-free threshold.

`sazonov/closed_bound_cut.py` builds this family for the Main Axiom with cutoff c in place of 10 (so h = 2^c and the cut-free threshold is 2^h leaves, which `prove_feas_bot(c)` attains), checks each derivation with `check_nd`, checks every axiom against the pinned list, and checks that there is exactly one detour and that its bound has no free variable:

| cutoff c | d | DAG nodes | bound | largest term λ / α / π | cut-free threshold λ | λ after substituting the witness for w |
|---:|---:|---:|---|---:|---:|---:|
| 2 | 1 | 83 | u(3) | 8 / 16 / 32 | 16 | 16 |
| 3 | 1 | 123 | u(7) | 128 / 256 / 512 | 256 | 256 |
| 4 | 1 | 199 | u(15) | 32,768 / 65,536 / 131,072 | 65,536 | 65,536 |
| 3 | 4 | 124 | u(4) | 16 / 33 / 67 | 256 | 256 |
| 4 | 8 | 200 | u(8) | 256 / 513 / 1,027 | 65,536 | 65,536 |
| 5 | 16 | 348 | u(16) | 65,536 / 131,073 / 262,147 | 4,294,967,296 | 4,294,967,296 |

The cutoff-10 instance is this schema at c = 10 and was not executed: `feaslib.subst_term` walks terms as trees, and the smallest largest-term this family reaches there has 2^{512} leaves. The family’s minimum is the square root because a term with ℓ leaves over an eigenvariable of value at most V has value at most ℓ·V. No lower bound for derivations with closed-bound cuts is proved here, for this family or in general.

**What restores 2^{1024}.** The last column is the measurement that matters. Replace every eigenvariable of an eliminated existential by the witness term of the matching introduction, throughout the derivation: in later bounds, in matrices, in arithmetic instances and in Main Axiom instances. That is the ∃-conversion of normalisation, and with the permutation and quantifier-free conversions of §6, which introduce no term, it turns the derivation into a normal one whose terms are the substituted terms. The cut-free bound of §4 applies to that normal derivation. Hence:

> If a derivation of ⊥ from FEAS has only existential and quantifier-free detours, and L bounds the leaf count of every term after every cut eigenvariable has been replaced by its witness, then L ≥ 2^{1024}.

Stripped of its vocabulary this is the cut-free theorem applied to the normal form; it says that cuts do not help once what they abbreviate is charged. It is a condition on substitution closure of the term budget, not on the syntax of cut formulas, and no local grammar of Δ₀ bounds equivalent to it is given here. Three weaker conditions fail, each by a derivation above: v ∉ FV(t) (first table); closed bounds (second table); expanded bounds within the budget (in the second table the bound is already closed and expanded, and the term that grows under substitution is the Main Axiom instance D_d(w)). Allowing the expanded terms a constant factor over L changes the threshold by that factor. The statement is a paper argument resting on §4 and §6. The Lean theorem `feas_metatheorem` covers the cut-free sequent calculus only, and `closed_bound_cut.py` measures the substituted maximum for its own family, where it equals the threshold in every run.

**Bounded induction.** Nothing is proved here. An induction axiom for a Δ₀ formula up to a bound t stands for val(t) cuts, so the obligation above would have to be met by the unrolled induction. The paper gives no theorem.

**Multiplication.** Parikh’s Theorem 4.4, for the theory PB which is IΔ₀, says that a provable statement ∀x∃y A(x, y) with A bounded is witnessed by y < x^k+k for some fixed k. In a language with ·, iterated multiplication builds a term of value 2^{1024} whose leaf count is on the order of the number of multiplications, not on the order of the value. A unary squaring symbol shortens that term again. This is why the polynomial theory POL in the same section uses a triple logarithm, ∀y (⌊log₂⌋⌊log₂⌋⌊log₂⌋ y < 10), and why it forbids a function symbol for x ↦ x² even though the term x·x is legal. FEAS has neither · nor squaring. The first construction above shows that an eigenvariable bound by a cut does in FEAS what the doubling symbol f does in Fact 3: both refute the Main Axiom with a largest term of 1,026 leaves.

## 8. What was checked, and what was not

`check_feas.py` calls the derivations in `proofs.py`, checks natural-deduction well-formedness and Prawitz normality in `feaslib.py`, and checks the cut-free translation in `lk.py`. The run that wrote `results.json` is the source of every integer in the tables above. A separate one-line ex-falso derivation of M(ν(1025)) was checked the same way and is reported in §5; it is not a row of `results.json`.

The truth of the fourteen axioms on all of ℕ is the induction in §2. The machine contribution is the box, with the point counts printed there, and the two edges of the Main Axiom.

`bounded_cuts.py` and `closed_bound_cut.py` are separate runs against the same `feaslib.py` checker; the integers in §7 are their printed output. The second was run at cutoffs 2 to 5 and not at the paper’s cutoff 10.

The lower bounds in §4 and §5 are proved from Herbrand’s form as Sazonov states it, from val(t) ≤ λ(t), and from the shape of the fourteen axioms. The checker shows that the bounds are attained. It does not search for a smaller proof. The DAG line counts of the witness derivations and of Fact 3 are sizes of these derivations. The DOUB-instance counts are the line lower bounds that the same proofs attain.
