# Orevkov 1982 (1979), "Lower bounds for increasing complexity of derivations after cut elimination"

**Citation.** V. P. Orevkov, "Lower bounds for increasing complexity of derivations after cut elimination", Journal of Soviet Mathematics 20 (1982), no. 4, 2337-2350. DOI 10.1007/BF01629444. Translation of В. П. Оревков, «Нижние оценки увеличения сложности выводов после устранения сечений», Зап. научн. сем. ЛОМИ 88 (1979), 137-161 (submitted 21 November 1979).
**Text.** `/Users/ember/paperbin/orevkov1982-lower-bounds-for-increasing-complexity-of-derivations-after-cut-elimination.pdf` (+ `.txt`). The pdf is a scan of the Plenum translation. Its text layer is usable for prose and useless for formulas (the formulas are typeset by hand-lettering in the translation). Every formula below was read from page renders (pdftoppm, 110 dpi), not from the text layer.
**Read.** Full text, all 14 pages, prose from the `.txt` and all displayed formulas from page images of pp. 2337-2347 and 2349-2350. Page 2348 (the remaining derivation figures and size tables for Theorem 5b) was read only in the text layer, where the figures are garbled; nothing below depends on it. The Russian original was not obtained; all quotations are from the English translation, so the translator's wording ("lateral formula" for боковая формула, "auspiciousness of the empty set" for the inverse method's благоприятность) is not Orevkov's.

## What it says

### The formulas

Language: one ternary predicate letter P, no equality, no function symbols (Sections 1-3); one unary function symbol f is added in Sections 4-6. Notation (p. 2339):

> A_0(α) ⇌ ∀w_0 ∃v_0 P(w_0, α, v_0);
> C_1(α,β,γ) ⇌ ∃z(P(α,β,z) & P(z,β,γ)); C_2(α,β,γ) ⇌ ∃y(P(y,b_0,α) & C_1(β,y,γ));
> C ⇌ ∀u v w (C_2(u,v,w) ⊃ P(v,u,w));
> B_0(α) ⇌ ∃v_0 P(b_0,α,v_0); B_{i+1}(α) ⇌ ∃v_{i+1}(P(b_0,α,v_{i+1}) & B_i(v_{i+1}))

and the formula (1), "denoted by C*_k", is

> ∀b_0((A_0(b_0) & C) ⊃ B_k(b_0)).

Written out (p. 2337): ∀b_0((∀w_0∃v_0 P(w_0,b_0,v_0) & ∀uvw(∃y(P(y,b_0,u) & ∃z(P(v,y,z) & P(z,y,w))) ⊃ P(v,u,w))) ⊃ ∃v_k(P(b_0,b_0,v_k) & ∃v_{k-1}(P(b_0,v_k,v_{k-1}) & ... ∃v_0 P(b_0,v_1,v_0)...))).

Intended meaning (p. 2339): "2_{-1} = 0, 2_0 = 1, 2_{i+1} = 2^{(2_i)} (i ≥ 0)"; φ(x,0) = x+1, φ(x,y+1) = φ(φ(x,y),y), so "φ(x,y) = x + 2^y"; in the model 𝔐 on the natural numbers "b_0 is interpreted as 0, and P(α,β,γ) as φ(α,β) = γ. Under this interpretation the formula A_0(b_0) & C means that the function φ is definable with the help of (2). The formula B_i(b_0) is also satisfied by the model 𝔐, while the unique possible values of the variables v_0, v_1, ..., v_k are, respectively, 2_k, ..., 2_1, 2_0."

So P(x,y,z) is the graph of x + 2^y = z. A_0(b_0) says: every w has a successor (w + 2^0 exists). C says: if u = y+1 and w = (v + 2^y) + 2^y then w = v + 2^u. B_k(b_0) says: the chain 0 + 2^0 = v_k, 0 + 2^{v_k} = v_{k-1}, ..., 0 + 2^{v_1} = v_0 exists, i.e. 2_k exists. Note Orevkov's tower starts at 2_0 = 1, so his 2_k is a tower of k twos (2_1 = 2, 2_2 = 4, 2_3 = 16, 2_4 = 65536).

### What is counted

Section 1 (p. 2338), verbatim:

> Derivations in 𝔓 can be described firstly in the form of trees, as is usual in the structural theory of proofs, and secondly in the form of linear sequences of sequents. One should note that in treelike derivations, each occurrence of a sequent, with the exception of the lowest, is a premise of exactly one application of a rule; however, in the linear form of notation, one and the same occurrence of a sequent can serve as the premise of several applications of rules. In what follows, if nothing is said to the contrary, we shall consider only derivations described in the form of trees.
>
> Let 𝔇 be a derivation in the calculus 𝔓. By the length of 𝔇 is meant the total number of occurrences of sequents in 𝔇, and by the height of 𝔇 is meant the number of sequents in the longest branch of 𝔇. The length of the derivation 𝔇 will be denoted by t(𝔇), and the height by h(𝔇). By the l-complexity of the derivation 𝔇 will be meant the number of distinct sequents occurring in 𝔇. The l-complexity of 𝔇 will be denoted by l(𝔇). It is clear that the l-complexity is equal to the length of the derivation 𝔇, written in linear form. [...] Also, we have here the condition:
> h(𝔇) ≤ l(𝔇) ≤ t(𝔇) ≤ 2^{h(𝔇)} − 1.

Three measures, all counting sequents, none counting symbols: t = tree size (occurrences), l = dag size (distinct sequents), h = height (sequents on the longest branch). Symbol size of formulas and of terms is not charged.

Calculi (pp. 2338-2339). G*: sequent calculus with axioms Γ', A, Γ'' → Δ', A, Δ'' for arbitrary formula A, the cut rule (Γ → Δ, A; Γ, A → Δ / Γ → Δ, context-sharing), and the rules of Kleene's G4 with the main formula kept in every premise; no explicit structural rules (they are admissible without increasing h or t, "but can, generally, increase the l-complexity"). A calculus is "G*-admissible" if each of its rule applications is structural or becomes a G* application after adding formulas to premises; LK, LJ, Kleene's G1-G3 are G*-admissible. A derivation is "quantifier cut free if [...] a cut formula of any application of a cut rule in 𝔇 does not contain quantifiers". Lemma 1: a quantifier-cut-free derivation in a G*-admissible calculus converts to one in G* without increasing length or height. PG⁻: the single-succedent (intuitionistic-style) fragment without the rules for ∨ and ¬, with cut, non-atomic axioms allowed; derivations in PG⁻ convert "without change of complexity characteristics into derivations in the classical, constructive (i.e., intuitionistic), minimal and positive predicate calculi". All upper bounds are for PG⁻; all lower bounds are for any G*-admissible calculus.

### Theorems

**Theorem 1** (p. 2340). "For any nonnegative integer k: a) one can construct in the calculus PG⁻ a derivation 𝔇 of (1) such that there are no cuts in 𝔇 and

> h(𝔇) = 2·2_k + 8·2_{k-1} + 2k + 5 < t(𝔇) < 24·2_k;

b) for any G*-admissible calculus 𝔓 and for each quantifier cut free derivation 𝔇 of (1) in the calculus 𝔓,

> h(𝔇) ≥ 2·2_k + 1."

The lower bound is on HEIGHT, hence a fortiori on l (dag size) and t (tree size), and it holds with propositional (quantifier-free) cuts allowed.

Proof of a): with Γ the list P(b_0,b_0,b_1), P(b_1,b_0,b_2), ..., P(b_{2_k − 1}, b_0, b_{2_k}), build derivations 𝔇_{n,m} of Γ, C → P(b_n, b_m, b_{φ(n,m)}) by "simulating the process of calculating the function φ with the help of (2)"; h(𝔇_{n,m}) = 8m+1, t(𝔇_{n,m}) = 11·2^m − 10. The tree has one eigenvariable per number up to 2_k. Exact length (p. 2341): 2·2_k − 8k − 6 + 11·Σ_{i=0}^{k} 2_i.

Proof of b) (pp. 2341-2342): invert →∀, →⊃, &→ to get a derivation of A_0(b_0), C → B_k(b_0) with h not increased; rename so that the eigenvariables introduced by ∃→ on ∃v_0 P(b_i,b_0,v_0) are b_1, ..., b_N in order, with every side formula of ∃→ of the form P(b_i, b_0, b_{i+1}) (the derivation can only obtain new individuals by taking successors). Lemma 2: "If in the derivation 𝔇'' the variable b_n occurs freely, then h(𝔇'') ≥ 2n+1." Lemma 3: "If k > 0, then in the derivation 𝔇'' the variable b_{2_k} occurs freely." Lemma 3 is proved by defining regular applications of →∃ of rank i (side formula P(b_0, b_j, b_l) & B_i(b_l) with l = 2^j, true in 𝔐), deleting all irregular ones (possible because their side formula has a false atom, which is added to the succedent list Γ̄ of all false atoms), and noting that if no regular application of rank k remained, B_k(b_0) could be deleted everywhere, leaving a derivation of Γ, A_0(b_0), C → Γ̄, which is refuted in 𝔐. The argument is a Herbrand-style count: a quantifier-cut-free proof must name the witness 2_k, and names are only produced one successor at a time.

**Theorem 2** (p. 2343). "For any k one can construct in the calculus PG⁻ a derivation 𝔇 of (1) such that in 𝔇 there is exactly one cut and

> h(𝔇) ≤ 6k + 18, t(𝔇) ≤ 41k + 7. (4)"

Proof. The cut formulas:

> Ā_0(α,δ) ⇌ ∃v_0 P(α,δ,v_0); Ā_{i+1}(α,δ) ⇌ ∃v_{i+1}(A_i(v_{i+1}) & P(α,δ,v_{i+1}));
> A_{i+1}(α) ⇌ ∀w_{i+1}(A_i(w_{i+1}) ⊃ Ā_{i+1}(w_{i+1}, α)).

"We note that the degree, i.e., the number of occurrences of logical connectives, of the formula A_i(α) is equal to 6·2^i − 4, where i ≥ 0." A_0(α) says x ↦ x + 2^α is total; A_{i+1}(α) says the class A_i is closed under x ↦ x + 2^α. Derivations 𝔇̄_i of A_0(b_0), C → A_i(b_0), cut free, with h(𝔇̄_1) = 20, t(𝔇̄_1) = 25 and h(𝔇̄_i) = 25, t(𝔇̄_i) = 34 for i ≥ 2: "To get a linear upper bound on the derivation of (1) it is important that the length of the derivation 𝔇̄_i for i ≥ 2 does not depend on i" (p. 2344). Derivations 𝔇̃_i(γ) of A_0(b_0), C, A_i(γ) → B_i(γ), with t(𝔇̃_i(γ)) = 2, 10, 41i − 10 for i = 0, 1, ≥ 2. One cut on A_k(b_0) joins 𝔇̄_k and 𝔇̃_k(b_0). The short proof is tree-like; no dag sharing is used.

The number 253 in the abstract is 41·6 + 7; the bound 10^19200 there is 2_5 = 2^65536 ≈ 10^19728 less the logarithmic loss of Theorem 6b.

**Remark 1** (p. 2344). "One can prove that for any G*-admissible calculus 𝔓 and for each derivation 𝔇 of (1) in 𝔓, l(𝔇) ≥ k + 4." (Stated without proof. So the with-cut length is Θ(k) in the number of distinct sequents.)

**Remark 2** (p. 2344). "One can prove that any derivation 𝔇 in the calculus G* can be reconstructed into a derivation 𝔇' without cuts, such that the last sequent of 𝔇 coincides with the last sequent of 𝔇', h(𝔇') ≤ 2_{3·l(𝔇)} and [a second bound in terms of h(𝔇) whose subscript I could not read reliably in the scan; it is a tower of height about 2^{h(𝔇)+1} + h(𝔇)]. Consequently, the derivation 𝔇_k can be reconstructed into a derivation of (1) without cuts, whose height does not exceed 2_{123k+21}. The main difference of this upper bound from the lower in Theorem 1 is the coefficients 123 of k." He adds that (1) has derivations in PG⁻ of height at most [log_2(k+1)] + l for a fixed l, so that in terms of height the gap between with-cut and without-cut is a tower in 2^h.

**Theorems 3, 4** (pp. 2344-2346), Skolemized form: sequent (5) is ∀w_0 P(w_0, b_0, f w_0), C → B_k(b_0). Theorem 3: with cut, h ≤ 6k+19, t ≤ 41k+17. For a derivation 𝔇, q(𝔇) is "the number of different terms substituted in lateral formulas of applications of rules →∃ and ∀→", r(𝔇) the greatest height of such terms; q(𝔇) ≤ l(𝔇) and q(𝔇) ≤ 2^{h(𝔇)−2}. Theorem 4: a) cut free in PG⁻ with h = 8·2_{k−1} + 2k + 3 ≤ t ≤ 26·2_k; b) for every derivation of (5) without quantifier cuts in a G*-admissible calculus,

> q(𝔇) ≥ 2_k, h(𝔇) ≥ 2_{k−1} + 2.

So with a successor function symbol the height lower bound drops by one exponential (the term f...f b_0 of depth 2_k can be built in one step), but the number of distinct instance terms, hence the dag size l, is still ≥ 2_k. Lemma 4 (p. 2345): a quantifier-cut-free derivation can be rewritten so that r(𝔇') ≤ r_0·q(𝔇), r_0 the functional height of the end sequent; proved by replacing instance terms by metavariables and solving the resulting unification problem (this is the "proof skeleton + unification" method later used by Krajíček and Pudlák for the number-of-lines measure). Lemma 5: r(𝔇) ≥ 2_k for (5).

**Theorem 5** (p. 2347), constructive existence. With A' ⇌ ∀w_0 P(w_0,b_0,f w_0), B⁻_0(α,β) ⇌ P(b_0,α,β), B⁻_{i+1}(α,β) ⇌ ∃v_{i+1}(P(b_0,α,v_{i+1}) & B⁻_i(v_{i+1},β)), B⁺_i(α) ⇌ (A' & C) ⊃ B⁻_i(b_0,α): "a) if the formula B⁺_k(t) is derivable in the constructive predicate calculus, then the term t coincides with the term f...f b_0 [2_k occurrences of f]; b) one can construct in the calculus PG⁻ a derivation 𝔇 of the formula ∃v_0 B⁺_k(v_0), such that h(𝔇) ≤ 7k + 17, t(𝔇) ≤ 55k + 14." A linear-length intuitionistic proof of an existential whose only witness is a term of size 2_k.

**Theorems 6, 7** (pp. 2349-2350), resolution and the inverse method. The clause set (7): P(x, b_0, fx); ¬P(y,b_0,u) ∨ ¬P(v,y,z) ∨ ¬P(z,y,w) ∨ P(v,u,w); ¬P(b_0,b_0,v_k) ∨ ¬P(b_0,v_k,v_{k−1}) ∨ ... ∨ ¬P(b_0,v_1,v_0). Length l(F) of a refutation = number of clauses including the empty clause (dag-like). Theorem 6: a) a refutation with l(F) ≤ 2·2_{k−1} + k + 5 exists; b) every resolution refutation has l(F) > 2_{k−1} − log_2(k+5). Proof of b): unfold F into a tree (at most 2^{l(F)−1} leaf occurrences), ground it, convert to a quantifier-cut-free sequent derivation with at most (k+5)·2^{l(F)−1} quantifier inferences, apply Theorem 4: (k+5)·2^{l(F)−1} ≥ 2_k. Theorem 7 (inverse method): upper 2·2_{k−1} + 2k + 10, lower l(F) > 2_{k−1} / log_2(k+5).

### Relation to "F(0), F closed under successor, ¬F(θ)"

Read "x exists" (x is in the domain of quantification) as "x is feasible". Then A_0(b_0) is exactly "the feasible numbers are closed under successor" and b_0 is the feasible 0; B_k(b_0) is "2_k is feasible"; C is one universally quantified Horn clause giving the recursion for the graph of x + 2^y. C*_k is the statement that the feasibility theory with θ = 2_k is inconsistent, with θ given not as a closed term but as the endpoint of a chain of k+1 instances of the relation P. The differences from the bare theory {F(0), ∀x(F(x) → F(Sx)), ¬F(θ)}:

1. Orevkov has no function symbols for + or exponentiation and no closed term for 2_k. The large number is named by a formula of size O(k).
2. He does have the ternary relation P and the axiom C. Without C nothing connects the successor relation P(·,b_0,·) to the relation P(·,y,·) for other y, and the short proof disappears. C is the only "arithmetical" axiom; there is no induction, no functionality or totality of P beyond A_0(b_0).
3. The short proof does not prove any statement of the form "F is closed under +". It proves the k+1 statements A_0(b_0), ..., A_k(b_0), where A_{i+1}(α) says "A_i is closed under adding 2^α". These are properties of the argument α, defined by formulas of quantifier depth growing with i, and the cut is on A_k(b_0). This is the same device as Solovay's inductive-cut shortening; no lemma about F itself is ever used. The assumption in the feasibility literature that such lemmas are unavailable "because F is not closed under +" does not block this proof: what is needed is comprehension-free first-order logic with cut on formulas of unbounded quantifier complexity, plus a relation symbol for the graph of the fast-growing function with its recursion clause.
4. The price is formula size: the cut formula A_k has 6·2^k − 4 connectives. Orevkov counts sequents, so this is free for him. In symbols the with-cut proof is of size about 2^k·k, against 2_k without quantifier cuts.

## What is unclear or disputed

- The paper is usually cited as "Orevkov's formulas have proofs with cut of size O(k) and no cut-free proof of size less than 2_k". Exactly: the O(k) is the number of sequent occurrences in a tree (t ≤ 41k + 7) with one cut whose cut formula has 6·2^k − 4 connectives; the lower bound is h ≥ 2·2_k + 1 on the height of any derivation without quantifier cuts, in any G*-admissible calculus. The symbol size of the short proof is exponential in k, not linear. Whether later textbook presentations of "Orevkov's formulas" make the short proof short in symbols as well I have not checked; it is not in this paper. (Pudlák's Lemma 2.2, `32-pudlak-1986.md`, does it for cuts in arithmetic by the Ferrante-Rackoff single-occurrence device.)
- The lower bound allows cuts on quantifier-free formulas. It says nothing about cuts on formulas of bounded quantifier depth d < k; the paper does not give the d-dependent hierarchy.
- Remarks 1 and 2 and the remark after Theorem 3 are stated "one can prove" with no proof. The second inequality of Remark 2 was not legible to me.
- Lemma 2 ("It is easy to prove") carries the factor 2 in the height bound and is not proved.
- 2_{−1} = 0, 2_0 = 1 here. Pudlák 1986 writes 2^x_k with 2^x_0 = x; Carbone writes e_2(n,x) with e_2(0,x) = x; Buss 1998 writes 2^x_i with 2^x_0 = x. Orevkov's 2_k is e_2(k,1) = e_2(k+1,0). Check indices before comparing constants.
- Theorem 1a states h(𝔇) < t(𝔇) strictly; for k = 0 both closed forms give 7 (h = 2·1 + 8·0 + 0 + 5, t = 2 − 0 − 6 + 11), so the strict inequality fails at k = 0.
- Model 𝔐 is called a "constructive model (in the sense of [6, Sec. 79])"; only its classical truth definition is used in the proof of Lemma 3.

## What a kernel that counts should take from it

- Three size judgements for the same derivation object, all computable by the checker: t (tree occurrences), l (distinct sequents), h (height), with the checked invariant h ≤ l ≤ t ≤ 2^h − 1. Add a fourth that Orevkov omits: total symbols. Orevkov's own example separates them: t = O(k) while symbols = Θ(k·2^k).
- A flag on cut: unrestricted / quantifier-free cut formulas only / none. Theorem 1b is a statement about the middle setting.
- Test case with known answers. Enter C*_k (it needs only one ternary predicate and no function symbols). For k = 0, 1, 2, 3: check the cut-free PG⁻ derivation of Theorem 1a and confirm h = 2·2_k + 8·2_{k−1} + 2k + 5 (k = 3: 2·16 + 8·4 + 6 + 5 = 75) and t = 2·2_k − 8k − 6 + 11·Σ_{i=0}^{k} 2_i (k = 3: 32 − 24 − 6 + 11·23 = 255). Check the one-cut derivation of Theorem 2 and confirm t ≤ 41k + 7, h ≤ 6k + 18, and the degree 6·2^k − 4 of the cut formula. For k = 6 the with-cut derivation has at most 253 sequents and is checkable; the cut-free one is not.
- The feasibility reading as a second test: relativize to F, i.e. hypotheses F(b_0), ∀w(F(w) → ∃v(F(v) & P(w,b_0,v))), C, and goal ∃ chain with all v_i in F. The derivation of Theorem 2 goes through with A_i relativized. This gives the repository a concrete short refutation of a feasibility theory for θ = 2_k: about 41k sequents, cut formula of size about 6·2^k. For θ = 2_6 (far beyond 2^1000) that is a few hundred steps and a cut formula of a few hundred connectives. Whether Sazonov's or Parikh's formulation excludes it depends on whether the language has P (or any symbol for the graph of exponentiation) with a recursion axiom such as C; this is the first thing to check in their axiom lists.
- A lower-bound certificate the kernel can state: "every derivation of C*_k with quantifier-free cuts only has h ≥ 2·2_k + 1". The proof method (rename eigenvariables to b_0, b_1, ...; each ∃→ step creates one successor; Lemma 2: b_n free implies h ≥ 2n + 1) is elementary enough to formalize for the specific calculus the kernel implements.
