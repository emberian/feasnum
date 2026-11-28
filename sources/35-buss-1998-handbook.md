# Buss 1998, "An Introduction to Proof Theory"

**Citation.** Samuel R. Buss, "An Introduction to Proof Theory", Chapter I of *Handbook of Proof Theory*, ed. S. R. Buss, Elsevier (North-Holland), 1998, pp. 1-78. (Volume data beyond "Handbook of Proof Theory, edited by S. R. Buss" are from memory, not from the file.)
**Text.** `/Users/ember/paperbin/buss1998-introduction-to-proof-theory-handbook-ch1.pdf` (+ `.txt`). Born-digital author's copy, 78 pages; printed page = pdf page. The text layer is exact for prose; stacked sub/superscripts are flattened (the tower `2^{||P||}_{2d+2}` appears as `22d+2` with `||P||` on the next line), so every bound quoted below was read from a page render (pp. 16, 37, 41, 42, 44).
**Read.** §1.2 complete (pp. 10-18: propositional sequent calculus PK, lengths of proofs, cut elimination, free-cut elimination, Tait calculus); §2.3.2-2.3.7 (pp. 32-33: LK, LK_S, LK_e); §2.4.1-2.4.7 complete (pp. 36-47: cut elimination with bounds, free-cut elimination, induction rules); §2.5.4 (p. 55: no recursive bound for Herbrand's theorem); §1.1.6 remarks (pp. 9-10). Not read: §1.1 proofs, §1.3 (resolution), §2.1-2.2, §2.4.8, §2.5.1-2.5.3, §2.5.5-2.6, §3. The whole text layer was searched for "Statman", "Orevkov", "lower bound", "nonelementary", "optimal", "speed-up".

## What it says

### Systems

PK (pp. 11-12): sequents `A_1,...,A_k → B_1,...,B_ℓ` of *sequences* of formulas. "Usually, the only initial sequents allowed are the logical axioms of the form A → A, where we further require that A be atomic." Rules: Exchange, Contraction, Weakening (left and right), "The weak structural rules are also referred to as just *weak* inference rules. The rest of the rules are called *strong* inference rules." (p. 11) Strong rules: Cut, and ¬, ∧, ∨, ⊃ left and right. Cut is context-sharing:

```
Γ → Δ, A     A, Γ → Δ
----------------------
        Γ → Δ
```

∧:left and ∨:right are the single two-premise-formula versions (`A,B,Γ→Δ / A∧B,Γ→Δ`), chosen (footnote 1, pp. 11-12) because it reduces "the number of rules of inference" and simplifies "the upper bounds on cut-free proof length".

LK (p. 32) adds ∀:left, ∀:right, ∃:left, ∃:right; "proof lengths are still measured in terms of the number of strong inferences in the proof. The quantifier inferences are, of course, considered strong rules of inferences." LK_S allows initial sequents from a set S of sequents; LK_e is LK with the equality initial sequents `→ s=s`, `s_1=t_1,...,s_k=t_k → f(s⃗)=f(t⃗)`, `s_1=t_1,...,s_k=t_k, P(s⃗) → P(t⃗)` (p. 32). "In this chapter, we consider only tree-like proofs" for first-order logic (p. 33).

### The length measure (§1.2.5, p. 13)

"**1.2.5. Lengths of proofs.** There are a number of ways to measure the length of a sequent calculus proof P; most notably, one can measure either the number of symbols or the number of sequents occurring in P. Furthermore, one can require P to be tree-like or to be dag-like; in the case of dag-like proofs no sequent needs to be derived, or counted, twice. ('Dag' abbreviates 'directed acyclic graph', another name for such proofs is 'sequence-like'.)

For this chapter, we adopt the following conventions for measuring lengths of sequent calculus proofs: proofs are always presumed to be tree-like, unless we explicitly state otherwise, and we let ||P|| denote the number of strong inferences in a tree-like proof P. The value ||P|| is polynomially related to the number of sequents in P. If P has n sequents, then, of course, ||P|| < n. On the other hand, it is not hard to prove that for any tree-like proof P of a sequent Γ → Δ, there is a (still tree-like) proof of an endsequent Γ′ → Δ′ with at most ||P||² sequents and with Γ′ ⊆ Γ and Δ′ ⊆ Δ. The reason we use ||P|| instead of merely counting the actual number of sequents in P, is that using ||P|| often makes bounds on proof size significantly more elegant to state and prove.

Occasionally, we use ||P||_dag to denote the number of strong inferences in a dag-like proof P."

So: ||P|| = number of strong inferences (cuts and logical inferences; exchanges, contractions, weakenings cost 0), tree-like. Term size and formula size are not counted. On p. 17: "When we work with tree-like proofs, this corresponds exactly to the number of inferences in the corresponding Tait-style proof."

### Propositional bounds

Lemma 1.2.9 (p. 14): "Let Γ → Δ be a valid sequent in which there are m occurrences of logical connectives. Then there is a tree-like, cut free PK-proof P of Γ → Δ containing fewer than 2^m strong inferences." Proof: induction on m by the inversion theorem, removing one outermost connective per strong inference. Lemma 1.2.10 (p. 15): the same with m = number of distinct positively occurring plus distinct negatively occurring subformulas.

Propositional Cut-Elimination Theorem (§1.2.11, p. 16), stated without proof ("A proof can be given using the methods of Sections 2.4.2 and 2.4.3"): "Suppose P be a (possibly dag-like) PK-proof of Γ → Δ. Then Γ → Δ has a cut-free, tree-like PK-proof with less than or equal to 2^{||P||_dag} strong inferences."

### First-order cut elimination (§2.4, pp. 36-42)

Preliminary remark (pp. 36-37): "the undecidability of validity in first-order logic implies that the size of proofs (cut-free or otherwise) cannot be recursively bounded in terms of the formula being proved; instead, we wish to give an upper bound on the size of a cut-free LK-proof in terms of the size of a general LK-proof."

Definition 2.4.1 (p. 37): "The *depth*, dp(A), of a formula A is defined to equal the height of the tree representation of the formula; that is to say: dp(A) = 0, for A atomic; dp(A∧B) = dp(A∨B) = dp(A⊃B) = 1 + max{dp(A), dp(B)}; dp(¬A) = dp((∃x)A) = dp((∀x)A) = 1 + dp(A). The *depth* of a cut inference is defined to equal the depth of its cut formula."

"**Definition.** The *superexponentiation* function 2^x_i, for i, x ≥ 0, is defined inductively by 2^x_0 = x and 2^x_{i+1} = 2^{2^x_i}. Thus 2^x_i is the number which is expressed in exponential notation as a stack of i many 2's with an x at the top." (p. 37)

"**2.4.2. Cut-Elimination Theorem.** Let P be an LK-proof and suppose every cut formula in P has depth less than or equal to d. Then there is a cut-free LK-proof P* with the same endsequent as P, with size ||P*|| < 2^{||P||}_{2d+2}." (p. 37)

Lemma 2.4.2.1 (p. 37): "Let P be an LK-proof with final inference a cut of depth d such that every other cut in P has depth strictly less than d. Then there is an LK-proof P* with the same endsequent as P with all cuts in P* of depth less than d and with ||P*|| < ||P||²."

Lemma 2.4.2.2 (p. 41): "If P is an LK-proof with all cuts of depth at most d, there is an LK-proof P* with the same endsequent which has all cuts of depth strictly less than d and with size ||P*|| < 2^{2^{||P||}}."

How the proof goes (pp. 38-41). Lemma 2.4.2.1 is by cases on the outermost connective of the cut formula A, with subproofs Q of Γ→Δ,A and R of A,Γ→Δ, and makes a *global* transformation instead of Gentzen's local rank reduction. For A = ¬B: rewrite Q into a proof of B,Γ→Δ and R into a proof of Γ→Δ,B by deleting the ¬ inferences, cut on B; ||P*|| ≤ ||P||. For A = B∨C: Q* proves Γ→Δ,B,C; R is copied twice (R_B, R_C), two cuts; ||P*|| ≤ ||Q||+2||R||+2. For A = (∃x)B(x): for each of the k ∃:right inferences in Q introducing an ancestor of A with witness t_i, make a copy R_i of R with the eigenvariables replaced by t_i, and cut B(t_i) at that point in Q; "||P*|| ≤ ||Q||·(||R||+1) < ||P||²". For A atomic: graft a copy of Q onto each initial sequent A→A of R; "||P*|| ≤ ||R|| + ||Q||·(||R||+1) < (||Q||+1)(||R||+1) < ||P||²". Lemma 2.4.2.2 is by induction on the number of depth-d cuts: (2^{2^{||Q||}} + 2^{2^{||R||}} − 1)² < 2^{2^{||Q||+||R||+1}}. Each unit of cut depth costs two exponentials; d+1 depth levels (0..d) give the tower of height 2d+2. Weak inferences are free, which is what lets the copying steps be bounded this simply.

"**2.4.3. A general bound on cut elimination.** The upper bound 2^{||P||}_{2d+2} in the Cut Elimination Theorem is based not only on the size of P, but also on the maximum depth of the cut formulas in P. However, there is a general method that allows the bound to be expressed in terms of just ||P||. ... **Proposition.** Suppose P is an LK-proof of the sequent Γ → Δ. Then there is a cut-free proof P* of the same sequent with size ||P*|| < 2^{||P||}_{2||P||}." (p. 42) Proof: replace every non-atomic subformula that is not a term variant of a principal formula of a strong inference by a new atomic formula P_R(t⃗); then "every formula in P′ has depth less than ||P||", apply 2.4.2 with d ≤ ||P||−1, substitute back.

### Free-cut elimination (§2.4.4-2.4.7, pp. 42-47)

Definition 2.4.4.1 (p. 43): "Let P be an LK_S-proof. A formula occurring in P is *anchored* (by an S-sequent) if it is a direct descendent of a formula occurring in an initial sequent in S. A cut inference in P is *anchored* if either: (i) the cut formula is not atomic and at least one of the two occurrences of the cut formula in the upper sequents is anchored, or (ii) the cut formula is atomic and both of the occurrences of the cut formula in the upper sequents are anchored. A cut inference which is not anchored is said to be *free*. The proof P is *free-cut free* if it contains no free cuts."

Condition 2.4.4.2 (p. 43): no cut formula is "only weakly introduced" (has no direct ancestor in an initial sequent or as principal formula of a strong inference); can be assumed "without an increase in the size of the proof or in the depth of cuts".

"**2.4.5. Free-cut Elimination Theorem.** Let S be a set of sequents closed under substitution. (1) If LK_S ⊢ Γ → Δ, then there is a free-cut free LK_S-proof of Γ → Δ. (2) Let P be an LK_S-proof satisfying condition 2.4.4.2 and suppose every anchored cut formula in P has depth less than or equal to d. Then there is a free-cut free LK_S-proof P* with the same endsequent as P, with size ||P*|| < 2^{||P||}_{2d+2}." (p. 44) Via Lemma 2.4.5.1 (p. 44): a final free cut of depth d with all other free cuts of smaller depth is replaced with ||P*|| < ||P||², keeping anchored formulas anchored. The ∨ case is redone (p. 45) so that no S-sequents are discarded: "||P*|| ≤ ||R||·(||Q||+1) < ||P||²".

With induction (§2.4.6, p. 46): induction rule `A(b),Γ → Δ,A(b+1) / A(0),Γ → Δ,A(t)`; for S^n_2 the PIND rule `A(⌊½b⌋),Γ → Δ,A(b) / A(0),Γ → Δ,A(t)`. A formula is also anchored if it is a direct descendent of a principal formula of an induction inference. "**Free-cut Elimination Theorem.** Let T = S + Φ-IND be a theory of arithmetic, with S and Φ closed under term substitution. Let Γ → Δ be a logical consequence of T. Then there is a free-cut free T-proof of Γ → Δ. Furthermore, the size bounds of Theorem 2.4.5(2) apply to T-proofs." "The theorem also applies without modification to theories axiomatized with PIND in place of IND." An induction inference is one strong inference in ||P||.

Corollary 2.4.7 (p. 47): if S contains only formulas from Φ, Φ is closed under term substitution and subformulas, T = S + Φ-IND (or PIND), and every formula of Γ→Δ is in Φ, "Then there is a T-proof P of Γ → Δ such that every formula appearing in P is in Φ."

### Herbrand disjunction size (§2.5.4, p. 55)

For an LK-proof P of (∃x⃗)B(a⃗,x⃗), B quantifier-free, the number r of disjuncts in the Herbrand disjunction satisfies "r ≤ 2^{||P||}_{2||P||}", from 2.4.3; and "r can not be recursively bounded as a function of the formula (∃x⃗)B".

### Lower bounds: none

The chapter states **no** lower bound for cut elimination. Neither "Statman" nor "Orevkov" occurs anywhere in the file (text and bibliography searched). The words "lower bound", "nonelementary", "optimal" do not occur. The only pointers are to Pudlák's Chapter VIII: "the central questions concern the minimum lengths of proofs needed for tautologies in particular proof systems. This topic is treated in more depth in Chapter VIII in this volume." (p. 10) The Statman/Orevkov example attributed to this chapter in the task brief is not in it; in the Handbook it would be in Pudlák's chapter, which this file does not cover.

## What is unclear or disputed

- Theorem 2.4.5(2) reads "suppose every **anchored** cut formula in P has depth less than or equal to d". The proof is by induction on "the maximum depth of free cuts" (p. 43) and Lemma 2.4.5.1 concerns free cuts only, so "free cut formula" must be meant: the tower height depends on the depth of the cuts that are removed, and anchored cuts are not removed. Quoted as printed.
- The upper bounds are for ||P|| = strong inferences in tree-like proofs. They say nothing direct about symbol size: the ∃ case substitutes terms t_i for eigenvariables throughout copies of R, so terms can grow, and that growth is outside the measure. They also say nothing about dag-like first-order proofs; only the propositional statement on p. 16 takes a dag-like input, and its output is tree-like.
- "The value ||P|| is polynomially related to the number of sequents" holds only after replacing the endsequent by a subsequent Γ′→Δ′ (weakenings can otherwise be arbitrarily many), as the text says.
- Cut here is context-sharing (both premises have the same Γ, Δ) and contraction is free; a kernel with multiplicative cut and counted contraction gets different constants, though the same tower shape.
- The bound 2^{||P||}_{2d+2} is an upper bound from one particular procedure. Whether height 2d+2 is needed, rather than about d, is not discussed.
- The propositional bound on p. 16 is given without proof.

## What a kernel that counts should take from it

- **A measure.** `||P||` = number of strong inferences (cut, connective and quantifier rules, and induction rules where present); exchange, contraction, weakening cost 0; tree-like. Implement as the default counter, with `||P||_dag` (each distinct derived sequent counted once) as a second counter. The judgement "derivable in at most k steps" should say which.
- **A second parameter.** Cut depth d = max dp(cut formula), dp as in 2.4.1. The pair (||P||, d) is the natural index for the judgement `⊢_{k,d}`: Theorem 2.4.2 is then `⊢_{k,d} S ⟹ ⊢_{2^k_{2d+2}, cut-free} S`, and Lemma 2.4.2.2 is the one-level step `⊢_{k,d} ⟹ ⊢_{2^{2^k}, d−1}`.
- **Bounds to check mechanically.** (i) Lemma 2.4.2.1: one top cut of depth d eliminated with ||P*|| < ||P||²; the four transformations (¬, ∨/∧/⊃, ∃/∀, atomic) are explicit enough to implement, and the per-case inequalities `||P*|| ≤ ||P||`, `≤ ||Q||+2||R||+2`, `≤ ||Q||·(||R||+1)`, `≤ ||R||+||Q||·(||R||+1)` are test oracles. (ii) Lemma 1.2.9: a valid propositional sequent with m connectives has a cut-free tree proof with < 2^m strong inferences.
- **For the feasibility theory.** With S = {→F(0); F(a)→F(Sa); F(θ)→} as initial sequents closed under substitution, a refutation is an LK_S-proof of the empty sequent. Every cut on an atomic F(t) whose two occurrences both descend from S-sequents is *anchored* and survives free-cut elimination; the val(θ)-step refutation consists entirely of such cuts. Theorem 2.4.5 therefore gives: any refutation with k strong inferences and free cuts of depth ≤ d yields a free-cut-free one with < 2^k_{2d+2} strong inferences in which (by the subformula argument of 2.4.7) only atomic F(t) are cut. If a free-cut-free refutation needs ≥ val(θ) cuts (a statement to prove in the kernel, not in this chapter), then val(θ) < 2^k_{2d+2}, a lower bound on k of the form "tower-inverse of val(θ) at height 2d+2". This is the shape of a Parikh/Sazonov-style lower bound and the reason θ must be an iterated exponential, with height tied to the allowed cut depth, for the bound on k to be large.
- **Test case for the measure.** Check that the measure is insensitive to term size: the same proof skeleton with θ = S^{(n)}0 and with θ a short term has the same ||P||. A kernel that wants symbol size must add it as a separate counter; this chapter gives no bounds for it.
