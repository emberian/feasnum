# Van Bendegem 2012, "A Defense of Strict Finitism" (with Van Bendegem 1994, "Strict finitism as a viable alternative in the foundations of mathematics")

**Citation.**
(a) Jean Paul Van Bendegem, "A Defense of Strict Finitism", *Constructivist Foundations* 7(2) (2012), 141–149. No DOI; journal URL `http://constructivist.info/7/2/141`. An English version, "in a slightly modified form", of "Een verdediging van het strikt finitisme", *Algemeen Nederlands Tijdschrift voor Wijsbegeerte* 102(3) (2010), 164–183 (stated p. 148).
(b) Jean Paul Van Bendegem, "Strict finitism as a viable alternative in the foundations of mathematics", *Logique et Analyse* 37, no. 145 (1994), 23–40.

**Text.**
(a) `/Users/ember/paperbin/bendegem2012-a-defense-of-strict-finitism.pdf` (+ `.txt`). The journal's own PDF link now requires a login; the file was taken from the Wayback Machine capture `web.archive.org/web/20190807175805/https://constructivist.info/articles/7/2/141.vanbendegem.pdf`. Born-digital, three-column; the `.txt` is `pdftotext` in reading order and is reliable.
(b) `/Users/ember/paperbin/bendegem1994-strict-finitism-as-a-viable-alternative-in-the-foundations-of-mathematics.pdf` (+ `.txt`), from the journal's open archive `https://www.logiqueetanalyse.be/archive/issues87-220/LA145/LA145_03vanbendegem.pdf`. The PDF is a page scan with no text layer; the `.txt` is my tesseract OCR at 150 dpi, with `=== scan page NN ===` markers (scan page n is printed page n+22). Prose is reliable; formulas are not (⊨ subscripts, ⊕, ⊗, ∈, superscripts are all damaged).

**Read.** (a) full text including footnotes and references. (b) full OCR text; printed pp. 28, 30 and 37 were read from page images and the formulas quoted from those pages are from the images. Formulas quoted from other pages of (b) are reconstructed from the OCR and the surrounding definitions, and are marked.

## What it says

### The 2012 paper

It has no formal system and no theorem. Its stated scope (p. 141): "Should this succeed then of course the 'real' work, to formally build a full-fledged strictly finite mathematics, has not even begun."

**On Esenin-Volpin (p. 141), in full:**

> "Very often, the name Alexander Yessenin-Volpin (or Essenine-Volpin or Ésenine-Volpine) is mentioned as that of its founder. This is to be lamented for a couple of reasons. First of all, his papers, such as e.g., Yessenin-Volpin (1970), the most famous among them, are extremely cryptical, not to say nonsensical. Moreover, he had rather specific purposes in mind, which are not necessarily shared by strict finitists (including the present author). Incidently, Yessenin-Volpin himself described his approach as ultra-intuitionism not strict finitism. Very briefly, and doing him injustice, the central idea was the following: consider classical set theory, ZFC (Zermelo-Fraenkel with the choice axiom). We know, thanks to Kurt Gödel, that the consistency of this system cannot be shown by ZFC's own means. ... But, as Gödel himself remarked in his famous 1931 paper, it is not excluded that there exist finitary proof methods that are themselves not expressible in ZFC. This goal in mind, Yessenin-Volpin introduced so-called 'Zenonian' sets. Characteristic of this kind of set is that: first, if n belongs to it, then so does n + 1; and second, nevertheless, in its entirity, the set is finite. To give substance to this curious idea, he gives the following example: consider the set of all the heartbeats in one's youth. For each and every heartbeat there has been a next one. Still, there have only been but a finite number of heartbeats in one's youth. What has just been said probably already makes clear that Yessenin-Volpin's perspective can hardly be qualified as strict finitism, as in the latter the infinite is squarely banned from mathematics."

The only Esenin-Volpin item in the bibliography is the 1970 paper. Isles 1992 and 1994 are credited with "translating (some of) Yessenin-Volpin's ideas into a formal and accessible presentation".

**On Parikh (p. 142):**

> "A well-known approach is that of Parikh (1971), where a feasibility operator is added to PA, having the properties that, first, if natural numbers n and m are feasible then so is the sum n + m, and second, if natural numbers n and m are feasible, then so is the multiplication n × m, but, third, 2 to the 10000th power is not. Briefly, adding and multiplying always works, exponentiation does not. Obviously, this is no strict finitist approach, because for the strict finitist summation itself is also not closed."

**Origin claimed for strict finitism (p. 142):** "one of the best candidates would probably be an article from 1956 by David Van Dantzig with the title 'Is 10^10^10 finite number?'" with the gloss: "the idea is to start with n1 natural numbers forming a row S1, and then to look at the sums of these, obtaining another row S2, and so on. At no one particular moment does one have to deal with the entire row of naturals, and supposing one is able to add and multiply, this does not imply the possibility of exponentiation."

**The one piece of axiomatics (p. 142), attributed to Mycielski 1981.** Successor axioms "(s1) ∼(∃n)(s(n) = 0)" and "(s2) (∀n)(∀m)((s(n) = s(m) ⊃ (n = m))"; replace (s2) by

> "(s2)* (∀n)(∀m)((n ≠ s(n) & m ≠ s(m)) ⊃ (s(n) = s(m) ⊃ (n = m))."

which is "perfectly compatible with an additional axiom stating: (s3) (∃n)(n = s(n))", and "this number can serve as the greatest number."

**§3, continuous counting (pp. 143–144).** The sorites "(P1) A(1), (P2) (∀n)(A(n) ⊃ A(n + 1)), hence (C) (∀n)A(n)" with A(n) := "I can write down the number n on paper in the decimal system". He rejects (P2) by way of a grey zone: "For a specific initial fragment of the naturals, one can hold that A(n) is the case, from a certain number onwards that A(n) is definitely not the case, and for the region in between those, that it is, e.g., indetermined whether A(n) is the case or not." On the cost of the vagueness (p. 144): "If statements about numbers in the grey zone are indetermined, then nothing much can be said about them in mathematical terms anyway. In other words: these numbers are not useful."

**§4, the greatest number (p. 144).** Questions "Is L different from L + 1?" presuppose "that I can rightfully speak of L and L + 1"; "To the extent that one can speak about a number L + 1, I should be able to make a representation of it, which immediately implies that L is no longer the greatest number." Proposed definition: L is "the number about which no question whatsoever can be answered". Footnote 4 records the objection of Horsten and Batens that "Is L a number?" is then a question about L that has an answer, and says this "motivated the idea of a 'dummy' largest number".

**§5, object and language (pp. 144–146).** Objection B (p. 145): if the numbers are 1 to 100 and proofs are in a language over them, "Is it then not completely arbitrary to claim that proofs are limited in length, namely not exceeding 100 signs? For should the opposite be the case, then it suffices to take the number of signs used as a measure for a greater number."

His reply is a budget (p. 145):

> "we determinate an arbitrary upper limit by choosing a number L as the greatest number, this number being a fictitious one. Perhaps it is better to speak of a dummy as the greatest number. ... by determining L, one establishes a budget, within the margins of which not just all activities involving operations on numbers have to be accounted for, but also all reasoning about these operations, particularly theory building about the domain in question."

> "Suppose you have at your disposal a budget B and you are able to identify a specific amount of numbers, say up to N. Let us, for the sake of argument, assume that to label each number, one sign is sufficient. Then, N elements of the budget have been used, and what remains, i.e., B – N, can be used to talk about these N numbers. Let us limit ourselves to sums of two numbers, n + m. If one wants to write down all possible sums, then N² signs are needed to this effect. If one wants to write down all equalities, i.e., expressions of the form n + m = k + l, then N^4 signs are needed, and so on."

Order of determination (p. 145): "the first thing that should be determined is the theoretical budget. In function of this, it can then be calculated what the 'dummy' greatest, workable number is." From this he rejects physical bounds: arguments of the form "The greatest number should be equal to the amount of elementary particles in the universe ... can be dismissed right away because they totally disregard the contribution of theoretical considerations."

Regress (p. 146): "does this kind of approach not imply the need, given any budget, for an even bigger budget? ... The answer is simple: these costs at the meta-level should also be taken into account when drafting the original budget."

Cost of proof against cost of computation (p. 146): summing 1 + 2 + ... + n by n − 1 additions costs (n − 1)·K; by n(n + 1)/2 it costs 3K, "neglecting the cost of showing that both expressions introduced above are equivalent. Note that the total cost now has become independent of n itself!" Footnote 6 concedes the unit-cost assumption.

A counting bound (p. 145): "Imagine a world with N objects, where people in this world are asked to count objects by associating each object with another as its label. ... people using this particular, elementary counting act will only be able to count half of the objects present. ... Finitism does not imply countability."

**§6, poverty (pp. 146–148).** The theory "(a) (∀x) ∼ xRx, (b) (∀x)(∃y)xRy, (c) (∀x)(∀y)(∀z)((xRy & yRz) ⊃ xRz)" has only infinite models. His reading relativises every quantifier to named elements (p. 146):

> "(a)* (∀x)(((x = a) ˅ (x = b)) ⊃ ~xRx)
> (b)* (∀x)(∃y)((((x = a) ˅ (x = b)) & ((y = a) ˅ (y = b))) ⊃ xRy)
> (c)* (∀x)(∀y)(∀z)((((x = a) ˅ (x = b)) & ((y = a) ˅ (y = b)) & ((z = a) ˅ (z = b))) ⊃ ((xRy & yRz) ⊃ xRz))."

and the domain has one further unnamed element c; (b)* is satisfied for x = b by taking y = c, "This makes the statement trivially true" (p. 147). Second description of the same model (p. 147): take an infinite model, keep an initial part pointwise and squeeze "all that follows" into one element; "from the moment one ends up in 'the rest' of the elements, it does not matter what is being said".

The "book keeper's model" (p. 147): a classical proof is the main text; the relativising antecedents "(x = a) ˅ (x = b) ⊃" are margin text. "apparently there are mathematical proofs that allow the application of the book keeper's model. This means that, in the main text, there is no mention of limits and borders, or in other words, the main text can be considered as budget independent." Applied to Euclid (pp. 147–148): "Since any budget is finite, there will indeed come a moment when P can no longer be calculated, and in this sense there is a greatest prime number. ... In its margin, the budgetary constraints will appear, while the main text is nothing but the classical proof".

Footnote 7 (p. 148): "one has to be very careful not to introduce the potential infinite through ever larger budgets."

### The 1994 paper: the finite model and the largest number

This is where the formal content is. The claim (p. 24): "It is possible to formulate a strict finitist version of a classical infinite mathematical theory, such that the former is a proper extension of the latter". The method is Priest's collapsed models for LP, after Meyer–Mortensen.

**Language and classical semantics (pp. 25–26).** Language of PA: =, S, +, ·, 0; connectives ~, ∨, ∃. A model is M = (N, I, v_I) with N the standard natural numbers (fn. 2: "Non-standard models are not considered"). "A formula A is valid (⊨cl A) iff for all models M, v_I(A) = 1." So ⊨cl is truth in the standard model under every assignment, not provability in PA.

**Paraconsistent reformulation (pp. 26–27).** Values in {{0}, {0,1}, {1}}; = gets a positive extension I+(=) = {⟨n,n⟩ | n ∈ N} and a negative extension I−(=) = (N×N) \ I+(=). Clauses (reconstructed from OCR, they are the LP clauses): 1 ∈ v(~A) iff 0 ∈ v(A); 0 ∈ v(~A) iff 1 ∈ v(A); 1 ∈ v(A∨B) iff 1 ∈ v(A) or 1 ∈ v(B); 0 ∈ v(A∨B) iff 0 ∈ v(A) and 0 ∈ v(B); 1 ∈ v(∃xA) iff some x-variant gives 1; 0 ∈ v(∃xA) iff every x-variant gives 0. Validity ⊨pc: 1 ∈ v_I(A) in all models. "Theorem 1. ⊨pc B iff ⊨cl B" (p. 27), because over N no identity gets {0,1}.

**The finite model (pp. 27–28).** "N* is the following set: {[0], [1], [2], ..., [L, L⊕1, ...]}. Unless otherwise indicated, L is considered to be a fixed number." From the page image of p. 28:

> "(I1*) I*(0) = [0]
> (I2*) I*(Sx) = [I(Sx)]
> (I3*) I*(x+y) = [I(x) ⊕ I(y)]
> (I4*) I*(x.y) = [I(x) ⊗ I(y)]
> (I5*) ⟨I*(x), I*(y)⟩ ∈ I*+(=) iff there is a n ∈ [I(x)] and there is a m ∈ [I(y)] such that ⟨n, m⟩ ∈ I+(=)
> ⟨I*(x), I*(y)⟩ ∈ I*−(=) iff there is a n ∈ [I(x)] and there is a m ∈ [I(y)] such that ⟨n, m⟩ ∈ I−(=)."

"A formula A is r*-valid (⊨r* A) iff 1 ∈ v*_I*(A) for all models M*."

**Lemma (p. 28).** "For any formula A, for any classical model M and its derived model M*, we have: (a) If 1 ∈ v_I(A), then 1 ∈ v*_I*(A), (b) If 0 ∈ v_I(A), then 0 ∈ v*_I*(A)." Proof by induction on formulas; the atomic case is (I5*).

**Theorem 2 (p. 29).** "if ⊨cl B then ⊨r* B."

**Theorem 3 (p. 29).** Fin is defined by "A ∈ Fin iff there is no term t occurring in A such that I*(t) = [L, L⊕1, ...]", and "If B ∈ Fin then ⊨cl B iff ⊨r* B." Proof as printed: for i below L, [i] = i, so I* reduces to I and v* to v.

**Failure of consequence, Remark 2 (p. 30, from the page image).** The classical consequence

> "S^(L+1)0 = S^(L)0 ⊨r* S^(L)0 = S^(L−1)0"

fails: v*(S^(L)0 = S^(L−1)0) = {0}, "but v*(S^(L+1)0 = S^(L)0) = {0, 1}, as I*(S^(L+1)0) = I*(S^(L)0) = [L, L⊕1, ...]." Yet "⊨r* (S^(L+1)0 = S^(L)0) ⊃ (S^(L)0 = S^(L−1)0) where A ⊃ B stands for ~A ∨ B."

**The largest number (p. 34).** "the largest number is an inherently paradoxical idea. It is easy to show that if I*(x) = I*(y) = [L, L⊕1, ...], then both 1 ∈ v*(x=y) and 0 ∈ v*(x=y), hence the truth-value of x = y is {0, 1}. Thus, if [L, L⊕1, ...] is identified as the largest element of N* (a quite natural suggestion), then the rich finitist model tells us that it is both true and false that the largest natural number is equal to itself." The descent "(L+1 = L) ⊃ (L = L−1)" repeated down to 0 = S0 is blocked because modus ponens is not valid (pp. 34–35): the premises are {0,1}-valued and the conclusion is {0}.

**General method (p. 31).** "(i) Take any first-order theory T satisfying the only restriction that the number of predicates of T is finite. ... (iii) ... define an equivalence relation R over the domain D of M, such that D/R is finite. ... (iv) The model M/R or M* is a finite paraconsistent model of the given first-order theory T such that validity is extended." A "natural" R is one with a Theorem-3-style agreement on small terms. Sketches for Z and Q follow (pp. 31–33).

**Largest prime (pp. 35–36).** "Although on the syntactical level, there will be a proof of the statement that there is no largest prime number, in the model there definitely is. ... the theorem 'There is no largest prime number' will turn out to be true-false in any particular model M." Stated analogue of Löwenheim–Skolem (p. 36): "Given a paraconsistent first-order theory T with a finite number of predicates, if the theory has models (countable or uncountable), it has finite models."

**The model built without N (pp. 36–38, p. 37 from the page image).** "Nf = {0, 1, 2, ..., L}";

> "(D1) Succ: Nf → Nf, such that: if n < L, then Succ(n) = m (whatever m is) and if n = L, then Succ(n) = L.
> (D2) ⊕: Nf × Nf → Nf, such that: n ⊕ 0 = n; n ⊕ Succ(m) = Succ(n ⊕ m)
> (D3) ⊗: Nf × Nf → Nf, such that: n ⊗ 0 = 0; n ⊗ Succ(m) = (n ⊗ m) ⊕ n"

> "(I5f) If+(=) = {⟨If(x), If(y)⟩ | If(x) = If(y)}; If−(=) = ((Nf × Nf) \ If+(=)) ∪ {⟨L, L⟩}"

"Theorem 4. ⊨rf A iff ⊨r* A" (p. 38), by the bijection J(i) = [i] for i < L, J(L) = [L, L⊕1, ...]. "Corollary: if ⊨cl A then ⊨rf A."

Closing restriction (p. 39): "If the strict finitist is, in any reasonable sense of the word, strict, then he or she will allow only a finite number of names for numbers. ... an additional restriction must be made, to the effect that, e.g., only terms of a limited complexity are allowed, where the limitations refer to the number of operations (additions and multiplications) mentioned in the term. It therefore follows that, syntactically, the language of the theory over Nf is less expressive than the language of PA, hence it cannot be an extension."

On Esenin-Volpin (1994, fn. 5, p. 35): Isles's work "is closer to the original work of Yessenin-Volpin, one of the founding fathers of modern strict finitism."

### (i) Formal system or model

2012: none beyond (s1), (s2)*, (s3) and the relativised sentences (a)*–(c)*.
1994: the LP-valued finite models M* (quotient of the standard model by "collapse everything ≥ L") and Mf (saturating arithmetic on {0..L} with ⟨L,L⟩ in both extensions of =). Semantic only; no proof system, no notion of derivation length.

### (ii) Strongest objection to strict finitism it states

Objection B of 2012 §5 (pp. 144–145), which he calls "problematic" in its §4 form. Premises:
1. The strict finitist fixes a greatest number L.
2. To state and use L one needs expressions about numbers up to L (sums, equalities, proofs), and these are themselves finite objects that can be counted.
3. The number of such expressions exceeds L (already N² sums for N numbers), or else the bound on proof length is "completely arbitrary".
Conclusion: either the count of expressions is a number larger than L, so L is not greatest, or the theory cannot talk about its own syntax; iterating, "the potentially infinite is brought in".

The 1994 version (pp. 33–34): "the cardinality of the set of all additions is larger than L. Hence, L is not the limit, and the paradox is restored."

### (iii) Strict finitist reply given

2012: fix the total budget B first, charge numerals, statements, proofs and metatheory to it, and derive the dummy L from B (pp. 145–146). Statements with free variables are not charged for their instances.
1994: accept that L⊕1 = L and that L = L is true-false; block the descent to 0 = 1 by giving up modus ponens (pp. 34–35).

## What is unclear or disputed

- **The account of Esenin-Volpin does not match the texts.** In the 1970 paper a "Zenonian situation" is "every case in which the events of an infinite process are to be identified with the parts of a finite object" and the situation "in the narrower sense" is declared "impossible" (1970, pp. 8–9, checked by grep in `/Users/ember/paperbin/yessenin-volpin1970-ultra-intuitionistic-criticism-antitraditional-program.txt`). It is not a kind of set closed under successor. The string "heart" does not occur in the 1970 text; the example "les pulsations de mon coeur dans mon enfance" [the beats of my heart in my childhood] is in the 1961 French paper, as an example of a "suite naturelle concrète" [concrete natural number series] with no member equivalent to 10^12, and in Dummett 1975 p. 313. Van Bendegem cites only the 1970 paper and writes "youth". His wording is close to Dummett's. Esenin-Volpin's target is ZF (see the other notes), not ZFC. These checks were targeted greps, not a full read of the Esenin-Volpin papers.
- **The account of Parikh is wrong in detail.** Parikh's Theorem 2.1 adds a predicate F to a theory T ⊇ PA+ with axioms "(a) F(0), (b) (∀x)(∀y)(F(x) ∧ F(y) → (F(S(x)) ∧ F(x + y) ∧ F(x·y))), (c) (∀x)(∀y)(F(x) ∧ y < x → F(y)), (d) (∃x)(∃y)(F(x) ∧ F(y) ∧ ¬F(e(x,y)))" (Parikh 1971, p. 499, from the paperbin text; e is presumably exponentiation, not checked). It is a predicate, not an operator; successor closure is included; the non-closure axiom is existential. The theory with a named infeasible number is Definition 2.2 (p. 499): "(i) F(0), (ii) F(x) → F(S(x)), (iii) x = y → (F(x) → F(y)), (iv) F(x) ∧ y < x → F(y), (v) ¬F(θ), where θ is some fixed variable free primitive recursive term. The value |θ| of θ is m." It has no closure under + or ×, and no particular θ: the string "1000" occurs in the paperbin text of Parikh 1971 only in "a proof with over 10^1000 symbols" (p. 494). "2 to the 10000th power" is not in Parikh. These are greps of the Parikh text, not a full read.
- **1994 and 2012 disagree about Esenin-Volpin.** 1994 fn. 5 calls him "one of the founding fathers of modern strict finitism"; 2012 p. 141 says his perspective "can hardly be qualified as strict finitism".
- **Theorem 3 of 1994 is not well defined for formulas with variables.** Fin is defined through I*(t) for a particular I, but ⊨r* quantifies over all models, and clause (V4*) ranges the bound variable over all of N* including the top class. Under the reading "no term of A takes the top value under the given I", the sentence ∃x(Sx = x) is a counterexample: it is r*-valid (assign x the top class; then 1 ∈ v*(Sx = x)) and not classically valid. Under the reading "for every I", Fin contains only variable-free formulas with small closed terms, and the theorem is correct and trivial. The proof ("I* reduces to I") covers only the second reading. This is my analysis.
- **"Extension of classical number theory" means little here.** Theorem 2 is preservation of LP-designated value under a homomorphic collapse; the model also validates ∃x(Sx = x) and, by Theorem 2, its classical negation. ⊨cl is truth in N, so the "classical theory" extended is true arithmetic, and the metatheory uses N throughout §4. §7 removes N from the definition of Mf but Theorem 4 proves its adequacy by comparison with M*.
- **Misprints in 1994.** (V3*) as printed on p. 28 reads "0 ∈ v*(A ∨ B) iff 0 ∈ v*(A) and 1 ∈ v*(B)"; the second conjunct should be 0 ∈ v*(B), as in (V3f) on p. 37. (V2f) as printed on p. 37 reads "1 ∈ vf(~A) iff ~0 ∈ vf(A)" and "0 ∈ vf(~A) iff ~1 ∈ vf(A)", with a stray "~" that would turn LP negation into a different connective; (V2*) on p. 28 has no such sign. (D1) leaves Succ(n) for n < L as "m (whatever m is)".
- **2012 bibliography.** Mycielski 1981 is given as "Journal of Symbolic Logic 4: 625–633"; the volume is 46. The in-text "Van Bendegem (2002b)" and "(2003)" do not match the list's "(2002a)", "(2002b)", "(2003a)" consistently.
- **(s2)* is attributed to Mycielski 1981**, which I did not read. Mycielski's paper is about analysis with relativised quantifiers; whether (s2)* is there is unchecked.
- **The budget is never formalised.** No unit is fixed (signs, operations, proof lines), "neglecting the cost of showing that both expressions ... are equivalent" (p. 146) removes the one cost a proof checker would count, and footnote 7 admits the series of ever larger budgets is the potential infinite again.
- **Grey zone versus sharp L.** §3 rejects (P2) by a three-zone picture with an undetermined middle; §5 fixes a sharp dummy L by convention. The 2012 paper does not say how the two fit; the 1994 paper replaces the grey zone by one true-false point.

## What a kernel that counts should take from it

- A budget judgement in which the budget is primary and the largest numeral is derived: B is fixed; numerals, formulas and derivations are all charged to B; "feasible n" means "the numeral for n, and what the derivation in hand says about it, fits in what is left of B". Van Bendegem's arithmetic for this is: N one-sign numerals cost N; all sums n + m cost N²; all equations n + m = k + l cost N^4. A kernel can reproduce these as counts of instances of a schema, and check that a schematic statement with variables is charged once.
- Main text and margin: a derivation that never mentions the budget, plus side conditions (each term used is below the bound). The test is whether a classical derivation checks unchanged with the side conditions collected separately, and whether the collected conditions are satisfiable in the budget. Euclid's proof with P = p1·...·pn + 1 is his example: the main text is the classical proof, the margin says P is constructible.
- The saturating model Mf as a countermodel generator: Nf = {0..L}, Succ(L) = L, ⊕ and ⊗ by (D2), (D3), and = true-and-false at ⟨L, L⟩. For small L this is computable. It gives concrete instances where modus ponens fails: premises S^(L+1)0 = S^(L)0 and (S^(L+1)0 = S^(L)0) ⊃ (S^(L)0 = S^(L−1)0) are designated, conclusion S^(L)0 = S^(L−1)0 is {0}. A kernel that claims "feasible derivations from true premises give true conclusions" can be tested against this model.
- The sentence ∃x(Sx = x) and the pair (s2)*, (s3): a three-line theory with a largest number, consistent classically, to contrast with the Parikh-style theory where F is closed under successor and no largest feasible number exists.
- Summation as a cost test: Σ_{i≤n} i by n − 1 additions against n(n+1)/2 in three operations plus the cost of the proof of the identity. The second cost is what the kernel measures; the paper leaves it out.
- The counting bound "labels are taken from the same stock of N objects, so at most N/2 objects get counted" is a model of a checker whose own proof objects live in the memory it reasons about.
