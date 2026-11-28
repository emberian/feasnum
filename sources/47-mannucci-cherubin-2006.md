# Mannucci and Cherubin 2006, "Model Theory of Ultrafinitism I: Fuzzy Initial Segments of Arithmetic"

**Citation.** Mirco A. Mannucci and Rose M. Cherubin, "Model Theory of Ultrafinitism I: Fuzzy Initial Segments of Arithmetic (Preliminary Draft)", arXiv:cs/0611100v1 [cs.LO], 21 November 2006. 30 pages. Not published in a journal as far as the text shows; it describes itself as "the revised version of an invited conference talk" (p. 1; the Tennenbaum Memorial, CUNY, 6 April 2006, p. 27). The announced sequels II–IV are cited as "in preparation" (refs [20]–[22]).
**Text.** `/Users/ember/paperbin/mannucci-cherubin2006-model-theory-of-ultrafinitism-i-fuzzy-initial-segments.pdf` (+ `.txt`); https://arxiv.org/abs/cs/0611100. The text layer is from the TeX source, not OCR. It flattens sub- and superscripts (`2_1000` prints as `21000`, fractions come apart) and prints floor brackets as `x…y`. The PDF carries the date "November 26, 2024", an artifact of recompilation. Pages 11, 17, 21, 25 were rendered and read as images; formulas below are from the images.
**Read.** Full text, pp. 1–30, including footnotes and the reference list. Page numbers below are the PDF's own (printed at the foot of each page).

## What it says

### Layout

§§1–3 (pp. 1–13): programme and history; pp. 3–10 are a philological study of μυρίος and ἄπειρον in Homer, Hesiod, Herodotus, Anaximander, Zeno. §4 (pp. 14–18): fuzzy initial segments. §5 (pp. 18–23): "dissipative proof theory" and feasible consistency. §6 (pp. 23–26): a fuzzy Tarski-style semantics with a soundness and a completeness proposition. §7: programme. The mathematical content is §§4–6, about ten pages.

### Statements about earlier work (pp. 2, 11–12, 22)

On Troelstra and van Dalen (p. 2): "A. Troelstra and D. Van Dalen dedicate only a small section to Ultrafinitism […] as they themselves explain therein, there is no consistent model theory for ultrafinitistic mathematics."

On Esenin-Volpin (p. 11): "A second major character in this story is the Russian logician Yessenin-Volpin. In a series of papers (see for instance his 1970 manifesto [13]) he exposes his views on UF. Unfortunately, in spite of their appeal, his views are difficult to articulate: there is simply too much there (though, to be sure, David Isles has made a serious and quite successful attempt to clarify some of Volpin's tenets in [11]). One of the fundamental ideas put forth by Volpin is that *there is no uniquely defined natural number series*. Volpin's ruthless attach unmasks the circularity behind the induction scheme, and leaves us with various not isomorphic finite natural number series."

On Parikh (p. 11): "His celebrated 'Existence and Feasibility in Arithmetics' (1971) introduces an expanded version of Peano Arithmetic, enriched with a unary predicate F (where F(x) intended meaning is that x is a feasible number, in some unspecified sense). Mathematical induction does not apply to F, and a new axiom is added to PA saying that a very large number is not feasible. More precisely, the axiom says that the number 2_1000, where 2_0 = 1 and 2_{k+1} = 2^{2_k}, is not feasible. Parikh proves, among other important results, that the theory PA + ¬F(2_1000) is *feasibly consistent*: though obviously inconsistent from the classical standpoint, all proofs exhibiting its inconsistency are unfeasible, in the sense that the length of any such proof is a number n ≥ 2_1000."

On Sazonov (p. 12): "Quite recently, Vladimir Sazonov [10], has made a serious attempt at making more explicit the structure of Ultrafinitistic Proof Theory." Footnote 8 (p. 12): "In the cited paper the absolute character of being a feasible number is asserted, on some physical ground (Sazonov's actual position on this issue is more articulate, as it appears from his recent FOM postings). We do not share this belief." And p. 22: "In his proposal for an ultrafinitistic proof theory (see again [10]), Sazonov introduces two restrictions to ordinary proof theory: proofs must be physically realizable, and normal (or, which is equivalent, cut-free if one uses Gentzen's approach)." Their reading of the second restriction (pp. 22–23): "the cut rule 'hides' the actual complexity of a derivation. By 'unwrapping' it, one has a better sense of how complicated the proof actually is."

Also p. 17: a "classification of feasible numbers into 'size' (small, medium and large), due to Kolmogorov (and taken up by Sazonov)"; and p. 12 on Carbone and Semmes [30] investigating "the consistency of PA + ¬F(2_1000) and similar theories from a novel proof theoretical standpoint, involving the combinatorial complexity of proofs". The paper also places the start of the modern history at van Dantzig, giving "[8] in 1950" in the text (p. 10) and "Dialectica, vol 19, 1955" in the reference list (p. 28). Two citations in the Parikh paragraph are unresolved in the source ("([?], [?])", p. 12).

These statements are quoted for comparison with the primary sources; this note does not verify them. Two things are visible without the primary sources. (a) "PA + ¬F(2_1000)" as written is consistent; the theory meant must also contain F(0) and F(x) → F(Sx), which the sentence omits. (b) The bound is given as "length ≥ 2_1000" with no statement of what length counts (lines, symbols) or of any restriction on the proofs; check both against Parikh's theorem.

### Fuzzy initial segments (§4, pp. 14–18)

Setting (p. 14): an agent's "level of confidence that a particular number is within her reach" is a function G from N to [0, 1]. "G(n) = 1 shall indicate that n is definitely within reach, or *strongly feasible*. […] G(n) = 0 means that n is *unfeasible* […] All other values in between will be considered *feasible*, in some weak sense."

p. 14–15: "**Definition 1** A Fuzzy Initial Segment (FIS for short) of the Natural Number Series is a function G : N → [0 1] such that
1) G(0) = 1 (0 is a feasible number!)
2) ∀n G(n + 1) ≤ G(n) (G is monotonically decreasing)
3) ∀n G(n) = 1 ⇒ G(n + 1) > 0 (no jumps allowed)
A FIS is strict iff:
4) ∃k G(k) = 0 (not every number is feasible)"

p. 15: "**Definition 2** A regular FIS (RFIS) is a FIS such that the function R(n) = G(n) − G(n + 1) is not decreasing, in the feasible segment {n | G(n) > 0}."

Example (p. 15): "(♣) G_N(n) = max(1 − n/N, 0)". "Observe that, according to our definition, only 0 is strongly feasible in (♣)."

p. 16: "**Definition 3** A Fuzzy Initial Segment closed under a family of functions F is a function G : N → [0 1] such that:
1) G(0) = 1
2) G is not increasing
3) if t_1, …, t_k are in T(F) and f ∈ A is an n-ary function ∀i G(t_i) = 1 ⇒ f(t_1, …, t_k) > 0
4) ∃t ∈ T(F) such that G(t) = 0.
Given two FIS, G and G′, G′ dominates G if ∀k G(k) < G′(k).
The number n such that ∃t ∈ T(F) (n = length(t) ∧ G(t) > 0) and ∀t′ ∈ T(F) ¬(G(t) > G(t′) > 0 ∧ length(t′) < length(t)), is called the *feasibility radius* of the FIS."

Here T(F) is "the set of closed terms generated by F" (p. 16). The earlier informal statement of clause 3 (p. 14) is: "If t_1, …, t_n are terms in the algebra and G(t_1) = … = G(t_n) = 1 and f ∈ F is a n-ary function, then G(f(t_1, …, t_n)) > 0", with the gloss "it ought not to be possible to discriminate between the strongly feasible and the unfeasible using any of the functions in F" (the "castle and moat" picture, fn. 12).

p. 17: "define a new FIS as G′(n) = G(⌊log_2(n)⌋ + 1). **Proposition 1** Let G be weakly closed under f(m, n) = m + n + 2. Then G′ above is closed under multiplication. Also, G′ dominates G. The trivial proof uses the elementary properties of the logarithm: G′(m ∗ n) = G(⌊log_2(mn)⌋) ≥ G(⌊log_2(m)⌋ + ⌊log_2(n)⌋ + 2). Now, use 3) in Definition 3."

p. 17: "compare G_{2_N}(n) with G♯_{2_N}(n) = 1 − 2_n/2_N: their radius with respect to successor is the same […] Although the two FIS have the same length, G♯_{2_N} clearly dominates G_{2_N}."

p. 17: "Assume G is a FIS weakly closed under multiplication and such that G(2) = 1. Define another FIS by G^s(n) = G(2^n) […] **Proposition 2** The FIS G^s(n) is closed under addition." No proof.

Largest-number models (p. 17): quotient N by "n ∼ m ⇔ (G(n) > 0 ∧ G(m) > 0 ∧ n = m) ∨ (G(n) = 0 ∧ G(m) = 0)"; "for Amanda every number beyond the horizon is the same number, aka infinity." Attributed to Mycielski via Van Bendegem.

### Dissipative proof theory and feasible consistency (§5, pp. 18–23)

p. 19: "We intend to replace the foregoing implicit assumption by a new proof theory that allows for dissipative deductions, i.e. deduction where some degree of convincingness may be lost at each steps."

p. 19: "**Definition 4** A Truth Transfer Policy (TTP) P, is an assignment, for each logical rule R, of a function P_R : I^k → I, where k is the number of premisses in the rule. P will obey the following restrictions:
- The TTP of the axioms is the identity id : I → I.
- P_R(0, …, 0) = 0 for each rule.
- P_R(1, …, 1) > 0 for each rule.
- P_R(p_1, …, p_k) ≤ min(p_1, …, p_k)"

pp. 19–20: "Given a TTP P and a derivation p, we can associate an I-value to it, its P-credibility, by assigning to all the logical and non logical axioms a credibility value of 1, and applying P at every steps of the deduction. This recursive procedure produces a function F_P : ND−Derivations → [0 1] that will be referred to as the *P-based credibility measure*.
We shall say that A is a feasible consequence of the theory T under the TTP P iff there is a proof p of A from T such that F_P(p) > 0. If F_P(p) = 1, then A is a strong consequence of T.
We shall use the notation T ⊢_{F_P} A to say that A is feasibly derivable from T under F. If the derivation is strong, we shall indicate it as T ⊢!_{F_P} A
A theory T is P-feasibly consistent under F there are no feasible proofs under P of ⊥ from T."

(Sic: the last sentence lacks "iff". The text then refers to this as "Definition 5", but it is the tail of Definition 4; the item numbered Definition 5 comes later.) The system is natural deduction: "*ND−Derivations* will be the set of all correct derivation from logical and non logical axioms" (p. 19).

Stated consequences (p. 20): "1) T ⊢! A and T ⊢! B implies T ⊢ A ∧ B; 2) T ⊢! A and T ⊢! A ⇒ B implies T ⊢ B […] In general, it will not be true that T ⊢ A and T ⊢ A ⇒ B implies T ⊢ B: merging already barely feasible proofs of A and B may go beyond the horizon, constructing an unfeasible proof."

How length enters (p. 20): "what is the connection of the above with the usual way of thinking about feasibility of proofs, namely their length? Our TTP encompasses this view as a very special case; indeed, looking at the length of a proof as a measure of its convincingness basically corresponds to assigning the same constant erosion factor to each logical rule."

The worked example (pp. 20–21), in a Hilbert system where "only Modus Ponens has a non trivial dissipative policy":

    P(MP) = f : [0 1]^2 → [0 1],   f = max(0, min(p_{A⇒B}, p_A) − E),   0 < E < 1

"Now, suppose that we have a basic arithmetical theory, say Q, with a feasibility predicate, F( ), obeying F(0), F(n) ⇒ F(n + 1), but ¬F(2^1000) (no induction on the predicate F!). It is immediate to check that posing E = 1/2^1000, makes the theory feasibly consistent: the convincingness (obtained by iterated modus ponens) of F(n) is only 1 − n/2^1000." Note the bound here is the exponential 2^1000, not the tower 2_1000 of the Parikh paragraph; the paper does not comment on the change.

p. 21: "**Definition 5** A general credibility measure (GCM) for derivations is simply a fuzzy characteristic function F : ND−Derivations → [0 1].
A GCM F is well-behaved iff T ⊢_F A ⇔ T, ¬A is F-consistent.
A GCM F is factorable iff there exist a complexity measure c : ND−Derivations → N and a FIS G : N → [0 1] such that F = G ∘ c".

(Sic: as printed, well-behavedness equates derivability of A with *consistency* of T, ¬A. The use made of it on p. 25, "if it is not true that T ⊢ A, then the theory T ∪ {¬A} is F-feasibly consistent", shows the intended condition is T ⊢_F A ⇔ T, ¬A is *not* F-consistent.)

Sazonov's restrictions are then encoded (p. 22): physical realizability as a factorable GCM with c = "the standard 'number of symbols'" and a FIS "representing here the semi-set of feasible, i.e constructible numbers on a concrete machine"; normality as precomposition of a GCM with a computable map T : ND−Derivations → ND−Derivations, "the standard cut-elimination procedure".

Open questions posed by the authors (p. 23): "Question 1 Which factorable credibility measures are of the form F_P for a suitable TTP P? Question 2 The notion of well-behaved CGM appears to be critical […] which TTP are such that their generated GCM are well-behaved? Also, which measures of complexity and FIS combine to form well-behaved GCM?"

### Semantics and the two propositions (§6, pp. 23–26)

Restriction (fn. 19, p. 24): "we shall restrict ourselves to TTP-generated deduction systems […] we shall confine ourselves to a subset of ND which includes rules only for the set {∧, ¬, ∃} […] To which extent our arguments can b lifted to more general context is not clear at present."

p. 24: "**Definition 6** Let L be a first-order language and 𝔗 an assigned Truth Transfer Policy. A structure for (L, 𝔗) is an n-tuple M = (D, c_k, f_i, P_j) where domain, constants and function symbols are interpreted the usual way, whereas each n-ary predicate P becomes a fuzzy subset of (D)^n: P : (D)^n → [0 1]
Given an assignment s of the variables, we say that M satisfies the atomic predicate P(x_1, …, x_n) iff P(s(x_1), …, s(x_n)) > 0. In symbols, (M, s) ⊨ P. If the evaluation is 1, then we say that M strongly satisfies P ((M, s) ⊨! P).
Satisfaction is extended to arbitrary predicates by posing constraints to the shape of their corresponding fuzzy subsets […]:
1) P(x_1, …, x_n) ∧ Q(y_1, …, y_m) ≥ T_{∧−intro}(P(x_1, …, x_n), Q(y_1, …, y_m))
2) ¬P(x_1, …, x_n) = 1 − P(x_1, …, x_n)
3) ∃x P(x) ≥ T_{∃−intro}(P(c)), where c is any constant in M.
A 𝔗-model M for a theory T is a structure such that all axioms of T are strongly true in M."

The idea (p. 24): "the TTP for a specific connective should act as an lower bound for the 'degree of truth' in a given model."

p. 25: "Recall once again the theory T_0 = Q + ¬F(2^1000) of the previous section. Consider the structure M′ = (N, =, S, +, ∗, G), where G is the FIS G(n) = 1 − n/2^1000 (the interpretation of equality is the usual one). M_0 is a model of T_0, according to Definition 6."

p. 25: "**Proposition 3** Soundness. Let T be a first order theory. If T ⊢_𝔗 A, then for every 𝔗-model M of T, M ⊨ A. The proof is, just like its standard counterpart, by induction on the complexity of A."

p. 25: "**Corollary 1** A(x_1, …, x_n) ≥ min{F_𝔗(p_A)}, where p_A denotes a proof of A from T."

p. 25: "**Proposition 4** Completeness. Let 𝔗 be a TTP such that the corresponding GMC is well-behaved. If for every 𝔗-model M of T M ⊨ A, then T ⊢_𝔗 A.
Sketch of proof: if it is not true that T ⊢_𝔗 A, then the theory T = T ∪ {¬A} is F(𝔗)-feasibly consistent (here the well-behavior of 𝔗 is needed). The goal is to show that this theory has a model, thereby contradicting the assumption. Just like in the standard completeness theorem, we can construct a special model, the term model M_0, of a feasibly consistent completion of the theory T + ¬A. The key is defining truth in M_0: the value of a given predicate A^M(x_1, …, x_n) will be the minimum credibility value over all F(𝔗)-feasible proofs of A^M(x_1, …, x_n) from T. If no such proofs exists, one can 'feasibly complete' M_0 by adding either A^M(x_1, …, x_n) or its negation to it […] Indeed, Henkin's proof should be recoverable when one 'passes to the classical limit'." (pp. 25–26)

p. 26: "in our Definition 6, a structure can satisfy a formula and its negation at the same time."

### (i) Formal system, (ii) objection, (iii) reply

(i) Three definitions that together are meant as a system: FIS (Defs 1–3) as models of N with a fuzzy feasibility predicate; TTP and P-credibility (Def 4) as a graded derivability relation ⊢_{F_P} with "feasible consistency" = no derivation of ⊥ of positive credibility; fuzzy structures and 𝔗-models (Def 6). No axioms are fixed beyond the example theory Q + F(0) + (F(n) ⇒ F(n+1)) + ¬F(2^1000). The measure of a proof is not fixed: it is whatever the TTP computes, with "length" as the special case of a constant erosion per rule application.

(ii) The paper is written from inside ultrafinitism and raises no objection to it. The one criticism it makes of a strict finitist position is of Sazonov's absolute bound (fn. 8, p. 12): (P1) feasibility is asserted absolutely "on some physical ground"; (P2) physical bounds are revisable ("Perhaps new discoveries in Plank level physics will show that the estimated upper bound of 'particles' in the universe was way too small"); (P3) "Whereas logic should be able to account for physical limitations, it should not be enslaved by them"; hence feasibility must be a parameter, "contextual" (p. 13: "An object (a term, a number, a set) is feasible only within a specific context, that specifies the type of resources available"). The external objection it reports is Troelstra–van Dalen's, that there is no model theory.

(iii) The reply offered is the paper's own construction: make the bound a parameter G (and the proof measure a parameter P), so that Sazonov's system is one instance (p. 22).

## What is unclear or disputed

The paper is labelled a preliminary draft. The following are defects in the text as it stands; each was checked against the definitions quoted above.

1. The example theory is not feasibly consistent under the stated policy. The policy on p. 20 is f = max(0, min(p_{A⇒B}, p_A) − E). Because it takes the min of the premisses, the credibility of a derivation is 1 − E·h, where h is the largest number of modus ponens applications along any branch: it measures height in modus ponens, not length. The authors check one derivation (n successive modus ponens steps give F(n) credibility 1 − n/2^1000) and conclude consistency, but feasible consistency quantifies over all derivations of ⊥. Let A_k be ∀x(F(x) → F(S^{2^k} x)). A_0 is the axiom, and A_{k+1} follows from A_k by instantiating at x and at S^{2^k}x and composing, a fixed number c of modus ponens steps independent of k. So F(S^{2^1000} 0) has a derivation of modus ponens height about 1000·c and credibility 1 − 1000c/2^1000 > 0, and ⊥ follows from ¬F(S^{2^1000}0) with one more step. The formulas in this derivation contain terms of 2^1000 symbols, but the policy does not charge for symbols. If instead 2^1000 is given by a short closed term, the standard shortening by definable cuts is needed and I have not written it out for Q (from memory, not from a source read for this note: short refutations for exponential bounds are why Parikh's bound is a tower; confirm against the Parikh note). Either way "It is immediate to check" (p. 21) checks one proof, not all, and the claim is false for the numeral reading. A policy that charged every rule, or symbols, or forbade cut would change the calculation; the paper does not state one for which the claim is proved.

2. M_0 is not a 𝔗-model of T_0 under the natural policy. A 𝔗-model must make every axiom *strongly* true (value 1). The axiom ∀n(F(n) → F(n+1)) must be expressed with {∧, ¬, ∃} as ¬∃n(F(n) ∧ ¬F(n+1)). By clause 2 its value is 1 − v, where v is the value of the existential; by clauses 1 and 3, v ≥ T_∃(T_∧(G(n), 1 − G(n+1))) for each n. With G(n) = 1 − n/2^1000 and T_∧ = min, T_∃ = id (the policy of the §5 example, where only modus ponens dissipates), the inner value at n = 2^999 is about 1/2, so the axiom has value at most about 1/2, not 1. The claim "M_0 is a model of T_0, according to Definition 6" (p. 25) therefore fails unless T_∧ or T_∃ sends these values to 0, which Definition 4 permits (it requires only P_R(1,…,1) > 0) but which the paper does not specify. Also, T_0 is written "Q + ¬F(2^1000)", omitting F(0) and the successor axiom, and the structure is named M′ in one sentence and M_0 in the next.

3. The §5 and §6 systems do not match. The §5 example is a Hilbert system whose only dissipative rule is modus ponens. §6 restricts to natural deduction rules for {∧, ¬, ∃} (fn. 19), which has no modus ponens rule; the policy that the example depends on is not a policy of the system for which soundness and completeness are stated.

4. Proposition 3 (soundness): the proof is one sentence, and the induction named is the wrong one ("on the complexity of A"; soundness goes by induction on the derivation). The statement itself is in doubt. Definition 6 constrains values only for ∧ and ∃, only from below, and only by the *introduction* policies. Nothing bounds the value of a conclusion of an elimination rule (∧-elimination, ¬-elimination/⊥, ∃-elimination) in terms of the values of its premisses. A structure may assign A ∧ B value 1 and A value 0 without violating any clause, so ∧-elimination is unsound as the definition stands. Soundness can hold only for the introduction-only fragment or after adding clauses the paper does not give.

5. Corollary 1 has the inequality the wrong way for its stated purpose. If each proof p of A gives the lower bound F(p) on the value of A, the conclusion is value ≥ sup over proofs, and the following sentence says the term model should realise "the 'best' proof available". The corollary says "≥ min", and the completeness sketch also defines the term-model value as "the minimum credibility value over all F(𝔗)-feasible proofs". With min, adding a worse proof lowers the truth value, which contradicts the lower-bound reading of Definition 6.

6. Proposition 4 (completeness) is a sketch, labelled as such, and it does not go through as written. (a) Its hypothesis, well-behavedness, is the classical equivalence between non-derivability of A and consistency of T + ¬A, assumed rather than proved; Question 2 (p. 23) admits it is unknown which TTPs satisfy it. The paper itself says (p. 20) that ⊢_F is not closed under modus ponens, which is the property the classical proof of that equivalence uses. (b) The Lindenbaum step ("feasibly complete M_0 by adding either A or its negation") needs: if T is feasibly consistent then T + A or T + ¬A is. Classically this uses cut on the two refutations; under dissipation the combined refutation may have credibility 0 even though each has positive credibility, and conversely two positive-credibility refutations give no contradiction in T unless credibility survives the merge. No argument is given. (c) Witnesses for ∃ (Henkin constants) are not mentioned. (d) A 𝔗-model requires the axioms *strongly* true; the term model's values are credibilities of proofs, and an axiom has credibility 1 only via its trivial proof, so the min of item 5 would have to be a max here. (e) Since by Definition 6 a structure can satisfy both A and ¬A (any value strictly between 0 and 1), "T + ¬A has a model" does not contradict "every model of T satisfies A". The final step of the sketch ("thereby contradicting the assumption") therefore fails even if the model is built.

7. Definition 3 and Proposition 1. In clause 3, "f ∈ A" should be f ∈ F, the arity is given as n but k arguments are supplied, and "f(t_1,…,t_k) > 0" should be G(f(t_1,…,t_k)) > 0. "Dominates" is defined with strict inequality at every k, but every FIS has G(0) = 1, so no FIS dominates any FIS; "G′ dominates G" in Proposition 1 is false as stated and true with ≤ for n ≥ 1 (since ⌊log_2 n⌋ + 1 ≤ n). G′(0) is undefined (log_2 0). The proof drops the "+1" of the definition of G′; with it restored the inequality still holds by monotonicity, since ⌊log_2(mn)⌋ + 1 ≤ ⌊log_2 m⌋ + ⌊log_2 n⌋ + 2. Clause 3 quantifies over closed terms of T(F); for F = {m + n + 2} these denote only even numbers, so the clause does not literally apply to ⌊log_2 m⌋ when that is odd. The definition of "feasibility radius" has t free outside its quantifier. The remark after it says Definition 3 "is just a particular case of Definition 2, where F = {S}"; the intended statement is that Definition 1 is the case F = {S} of Definition 3.

8. The G♯ example (p. 17) is wrong. G_{2_N}(n) = 1 − n/2_N vanishes first at n = 2_N; G♯_{2_N}(n) = 1 − 2_n/2_N vanishes first at n = N. Their radii are 2_N − 1 and N − 1, not "the same", and G♯ does not dominate G (G♯(N) = 0 < G_{2_N}(N)). G♯ is also not "almost strongly feasible" at the start in any way G is not.

9. What a FIS models. By clauses 2 and 4 of Definition 1, the set {n : G(n) > 0} of a strict FIS is a finite initial segment with a largest element. Clause 3 ("no jumps") only prevents value 1 being followed by value 0. So the crisp statement "if n is feasible then n + 1 is feasible" is false in every strict FIS at the radius. The fuzzy semantics is supposed to recover it as an axiom of value 1, and item 2 shows that it does not under the natural policy. Compare the cut models in the Dean note, where F is closed under successor outright in a nonstandard model.

10. Citation details not verified here: van Dantzig's paper is dated 1950 in the text and 1955 (Dialectica 19) in the references; Parikh's title is given as "…in Arithmetics"; Mycielski is spelled "Mychielski". The Parikh and Sazonov attributions quoted above should be checked against the primary notes.

## What a kernel that counts should take from it

1. A credibility-valued judgement is a weighted version of "derivable in at most k steps", and the weights decide the theorems. The TTP of the example, max(0, min(p, q) − E), computes 1 − E·(modus ponens height). Sum-type policies (charge E per rule application, and subtract both premisses' losses) compute 1 − E·(number of steps as a tree); charging per symbol gives size. The kernel should expose the measure as a parameter with at least these three instances (height, tree-size, symbol-size) and DAG-size as a fourth, because item 1 above shows the example theory is refutable within budget under height and under step count, and only a symbol-size or cut-free measure rescues it.

2. Test case, directly from item 1: the theory F(0), ∀x(F(x) → F(Sx)), ¬F(S^{2^k} 0), with k small enough to run (k = 10 or 20). Enter the doubling derivation A_0, A_1, …, A_k. Record for each measure the cost of the refutation: height and step count are O(k); symbol count is O(2^k) because the terms S^{2^j}x are written out; with terms shared as a DAG it is O(k) again if S^{2^j} can be abbreviated, O(2^k) if not. This is the smallest example that separates the measures, and it is the content of README item 6 ("how short can it get?") for the numeral formulation.

3. Bound to check: under the per-step measure with budget 2^k, the paper's claim "feasibly consistent" is the statement that no derivation of ⊥ has fewer than 2^k steps. The kernel should refute it by exhibiting the O(k) derivation, then check which restriction restores it: forbidding cut (Sazonov's normality, as the paper reads him, p. 22) should force the chain of 2^k successor steps. That gives a concrete statement to prove in the kernel's metatheory: in the cut-free calculus, every derivation of F(S^m 0) from the two axioms uses the successor axiom at least m times.

4. The composition "GCM ∘ cut-elimination" (p. 22) is a definition of cost the kernel can implement literally: cost(p) = size(normalise(p)). It makes the cost of a derivation with cut equal to the cost of its normal form, which is the measure under which Sazonov's bound is meant to hold. It is computable only by running normalisation, so for the doubling proof it costs 2^k to evaluate; the kernel can instead prove the lower bound of item 3.

5. Non-closure under modus ponens as a required property: the paper's "T ⊢ A and T ⊢ A ⇒ B" need not give "T ⊢ B" (p. 20) is the same phenomenon as Gaifman's brute-force system (note 43) and as "derivable in ≤ k steps". The kernel's cut rule should add costs, k_1 + k_2 + 1, and the paper's "strong consequence" (credibility 1, cost 0) is the fragment where cut is free; a kernel analogue is a class of zero-cost rules (definitional unfolding, equality reasoning in Q) that can be chained without budget. Which rules are free is a design decision the paper leaves entirely open, and item 1 shows it is the decision that matters.

6. Not usable: Propositions 3 and 4. Do not cite this paper for "a completeness theorem for feasibly consistent theories"; the statement depends on an unproved hypothesis, the sketch has the gaps listed in item 6, and the semantics does not validate elimination rules. If a model theory for the kernel's bounded judgement is wanted, the cut models (Dean note) are the place to start.
