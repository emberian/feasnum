# Pudlák 1998, "The lengths of proofs"

**Citation.** Pavel Pudlák, "The lengths of proofs", Chapter VIII of S. R. Buss (ed.), Handbook of Proof Theory, Studies in Logic and the Foundations of Mathematics 137, Elsevier, 1998, pp. 547-637.
**Text.** `/Users/ember/paperbin/pudlak1998-the-lengths-of-proofs-handbook-ch8.pdf` (+ `.txt`), fetched from the author's page, https://users.math.cas.cz/~pudlak/length.pdf (97 pages, preprint typesetting with the handbook page numbers 547-). The text layer is pdftotext output of a born-digital file with a broken font encoding: the ligatures fi, ff, ffi, the symbols ≡, ≤, ≥, Ω, √ and most Greek letters are dropped (so "rst", "nite", "de ne"), and stacked sub/superscripts are flattened (2^0_n prints as "20n"). Statements quoted below were restored by reading the context; Theorems 5.2.1, 5.2.2 and Section 5.3 were checked against page renders of pp. 574 and 577.
**Read.** Sections 2 (types of proofs and measures), 3 (short formulas and short proofs: 3.1-3.5), the statements of 4.1, 4.2.5, 4.3.2-4.3.5, 4.4.1, all of 5 (cut-elimination bounds, 5.3 on feasibility theories), all of 6 (finite consistency statements), all of 7 (speed-up), and the paragraph of Section 11 on Parikh and Orevkov. Not read: Section 1 beyond the first page, the proofs in Section 4, Sections 8-10 (propositional proof systems, bounded arithmetic).

## What it says

### Measures (Section 2)

p. 550-551:

> The basic element of a proof, called a proof step, or a proof line, is a formula, a set of formulas, a sequence of formulas or a sequent [...] A proof is either a sequence or a tree of proof steps such that each step is an axiom or follows from previous ones by a deduction rule. [...] there are two possible forms of proofs: the tree form and the sequence form. In the tree form, a proof line may be a premise of an application of a rule only once, while in the sequence form it can be used again and again. The trivial transformation from the sequence form to tree form results in exponential increase of size.
> The most important measure of complexity of proofs is the size of a proof. We take a finite alphabet and a natural encoding of proofs as sequences (words) in a finite alphabet. Then the size of a proof is the length of its code.
> The next one is the number of proof lines. Trivially, the number of proof lines is at most the size, however, a proof may contain very large formulas, thus there is an essential difference between the two measures.
> Quite often it is important to bound the maximal complexity of formulas in the proof. Usually we consider the quantifier complexity or the number of logical symbols.

Notation (p. 551): |φ|, |d| sizes; "A ⊢_n φ, if φ has a proof of size ≤ n in A. [...] the number of proof steps. We shall distinguish it by writing A ⊢_{n steps} φ"; ‖φ‖_A = the minimal n with A ⊢_n φ. With modus ponens: ‖ψ‖_A ≤ ‖φ‖_A + ‖φ → ψ‖_A + |ψ| + O(1).

The fixed calculus (p. 552-553, 555) is the Hilbert-style system Gentzen attributes to Hilbert and Glivenko: modus ponens, two quantifier rules, 15 axiom schemas, plus equality axioms. Size-preserving relations between systems:

**Theorem 4.1** (p. 564, Krajíček 1994). "Let ‖φ‖_sequence resp. ‖φ‖_tree be the size of the smallest sequence-proof resp. tree-proof of a provable sentence φ in the Hilbert style calculus. Then there exists a polynomial p(x) such that ‖φ‖_tree ≤ p(‖φ‖_sequence)." So for SIZE with cut, tree versus dag is only polynomial. (For number of lines the trivial bound is exponential.)

**Theorem 4.2.5** (Krajíček 1989, Pudlák 1987). "Let π be a proof of φ and suppose π has smallest possible size. Then dp(π) = O(√(|π|·(dp(φ) + 1)))." A minimal-size proof has formula depth at most about the square root of its size.

**Theorem 4.3.2** (Parikh 1973, Farmer 1984, Krajíček 1989). "If φ has a proof with n steps, then φ has a proof with n steps and depth bounded above by O(n + |φ|)." "This result gives a bound on the size of a proof in terms of the number of steps, if we disregard terms or use a language without function symbols."

**Theorem 4.3.3.** "There exists a primitive recursive function F such that for every sentence φ and number n, if φ has a proof with n steps, then it has a proof with size bounded by F(φ, n)." **Problem 4.3.4**: can F be elementary? **Theorem 4.3.5** (Buss 1991): "Given a number n and a sequent Γ → Δ, it is not decidable whether Γ → Δ has a proof with ≤ n steps." So the judgement "derivable in ≤ k steps" (lines, with function symbols, terms uncharged) is undecidable for that sequent calculus, while "derivable with size ≤ k" is trivially decidable.

**Theorem 4.4.1** (Kreisel's conjecture for finite fragments). "There exists a primitive recursive function G such that for every formula φ(x) and numbers k, n, if φ(S^n(0)) has a proof with k steps and n > G(φ, k) then ∀x φ(S^n(x)) is provable." A k-step proof cannot distinguish the unary numeral S^n(0) from S^n(x) once n > G(φ,k). This is the number-of-steps form of "a short proof cannot use the size of a long numeral".

### Short formulas by iteration (3.2)

**Theorem 3.2.1** (Ferrante and Rackoff 1979). "Suppose ≡ is present in the language. Then, for every formula Φ(R, a), there exists an equivalent formula Φ*(R, a), in which R occurs only once."

**Theorem 3.2.3** ("Solovay [unpublished]"). "Suppose ¬ and at least one of the connectives →, ∨, ∧ are present in the language. Let φ_0(a) and Φ(R, a) be given. Then it is possible to construct formulas φ_1(a), φ_2(a), ... such that φ_{n+1}(a) ≡ Φ(φ_n, a) (6) have polynomial size proofs." Proof idea: define instead the graph ψ_n(a, y) of the truth value of φ_n ("truth will be represented by 0 and falsehood by anything different from 0"), so that both φ_n and ¬φ_n become positive statements about y, and the recurrence needs ψ_n only once, under a universally quantified disjunction over the t argument tuples (formula (8)). ψ_n has size O(n log n), or O(n) if bound variables are reused; "(6) has quadratic size proofs" (3.2.6).

### Solovay's cut shortening (3.4, 3.5)

p. 562, verbatim (symbols restored):

> We say that φ(x) is a cut in T if T proves
> φ(0), (14)
> ∀x(φ(x) → φ(S(x))), (15)
> ∀x,y(x ≤ y ∧ φ(y) → φ(x)). (16)
> If φ(x) satisfies only (14) and (15), then φ(x) is called inductive. Let φ(x) be inductive and assume that T proves x + 0 = 0 [sic], x + S(y) = S(x + y) and the associative law for +.
> Define ψ(x) by
> ψ(x) ≡_df ∀z(φ(z) → φ(z + x)). (17)
> Then one can easily show that ψ(x) is also inductive in T and
> T ⊢ ψ(x) ∧ ψ(y) → ψ(x + y); (18)
> (this construction is due to Solovay, unpublished). [...] Suppose that T contains exponentiation 2^x along with axioms
> 2^0 = S(0), 2^{S(x)} = 2^x + 2^x. (19)
> Then we can continue by first taking
> φ_1(x) ≡_df ψ(2^x). (20)
> We get that φ_1(x) is inductive (resp., is a cut) and
> T ⊢ ∀x(φ_1(x) → φ(2^x)), (21)
> since T ⊢ ψ(x) → φ(x). [...] Observe that the above construction is schematic, we could have assumed that φ is just a second order variable and derive (21) from (14)-(16). More precisely [...] there exists a formula Ψ(R, x) and a finite fragment of arithmetic T_0 such that
> T_0 ⊢ Ind(R(x)) → Ind(Ψ(R, x)) ∧ ∀y(Ψ(R, y) → R(2^y)).

**Theorem 3.4.1** (p. 563). "Let T be a sufficiently strong fragment of arithmetic; suppose φ_0(x) is inductive (resp. is a cut) in T. Then there exists a sequence of formulas φ_1(x), φ_2(x), ..., such that for each n, Ind(φ_{n+1}(x)) ∧ ∀x(φ_{n+1}(x) → (φ_n(x) ∧ φ_n(2^x))) (resp. the formula with Cut instead of Ind) has a proof in T of size polynomial in n."

What is needed and what is not: only that φ is inductive (0 and successor); NOT that φ is closed under + or downward closed. What T must supply: the function symbol + with x + S(y) = S(x + y), 0 + x = x and associativity; the function symbol 2^x with (19); and the logic must allow the quantified formula (17), in which φ occurs, in modus ponens. ψ is closed under + because of associativity: φ(z) → φ(z + x) → φ((z + x) + y) = φ(z + (x + y)). φ_1(x) = ψ(2^x) is inductive because 2^{S(x)} = 2^x + 2^x and ψ is closed under +.

3.5 (p. 563): "It is possible to go on and get cuts closed under more rapidly growing functions, but not for 2^x (unless φ(x) has some special properties)." With ω_n nondecreasing and 2_n^{S(x)} = ω_n(2_n^x): σ_n(x) ≡ ∃y(φ_n(y) ∧ x ≤ 2_n^y) is a cut contained in φ and closed under ω_n; ω_2(x) = x² gives closure under multiplication.

### Cut elimination: upper and lower bound (5.2)

**Theorem 5.2.1** (p. 574). "Suppose a sentence φ has a proof of size n and depth d (i.e., each formula in the proof has logical depth at most d). Then φ has a cut-free proof of size 2^n_{O(d)}." [2^x_k is the k-fold exponential of x; proof referred to Chapter I.] **Corollary 5.2.2.** "If φ has a proof of size n, then φ has a cut-free proof of size 2^n_{O(|φ|·√n)}." (From 5.2.1 and 4.2.5.)

**Theorem 5.2.3** (p. 575). "There exists a sequence of sentences ψ_1, ψ_2, ... such that ψ_n has a proof of size p(n), n = 1, 2, ..., where p is a fixed polynomial, and there is no cut-free proof of ψ_n with less than 2^0_n proof-lines for n = 1, 2, ...."

The theory A (p. 575): constant 0, S(x), +, 2^x; equality axioms; and

> 0 + x = x; x + (y + z) = (x + y) + z; x + S(x) = S(x + y) [sic, for x + S(y)]; 2^0 = S(0); 2^{S(x)} = 2^x + 2^x.
> Furthermore the theory contains a unary predicate symbol I(x) with interpretation "an initial segment of integers without the last element". Thus we also include the axioms saying that I is inductive:
> I(0), I(x) → I(S(x)). (31)

E^0(t) = t, E^{n+1}(t) = 2^{(E^n(t))}; "the value of E^n(0) is 2^0_n". ψ_n is ∃...(⋀A → I(E^n(0))), the existential closure of the negated universally closed axioms disjoined with I(E^n(0)).

Upper bound (Claim 5.2.4): by Theorem 3.4.1 with φ_0 = I. Lower bound (Claim 5.2.5): "Let t be a closed term of A with value in ℕ equal to m. Let α be a conjunction of term instances of axioms of A such that α → I(t) is provable in first order logic. Then α contains at least m term instances of the axiom I(x) → I(S(x))." Proof: if fewer than m instances I(t_j) → I(S(t_j)) occur, some i_0 < m is not the value of any t_j; interpret I(s) as "val(s) ≤ i_0"; all instances come out true and I(t) false. A cut-free proof of ψ_n yields such a tautology with k ≥ 2^0_n instances, and "since in the original proof d all [instances] must eventually merge into one formula, d must contain at least k ≥ 2^0_n proof-lines." "any Herbrand disjunction for ψ_n must have at least 2^0_n disjuncts."

So the theory A + I is exactly "F(0), F(x) → F(Sx)" over a language with + and 2^x, and the pair of bounds is: with cut, size polynomial in n; without cut, at least 2^0_n lines (a tower of n twos, counted in lines, tree or sequence), to derive I(E^n(0)).

### Feasibility theories (5.3)

p. 577, verbatim:

> The approach of finitists is to discard it as meaningless and ask instead whether there is a feasible proof of contradiction from our axioms of set theory. [...] Now we only want to show that there are theories, not quite unnatural, which are inconsistent but in which no feasible proof of contradiction exists. Such theories have been considered by several researchers including Parikh [1971], Dragalin [1985], Gavrilenko [1984] and Orevkov [1990]; the first and the most influential was the paper of Parikh.
> Let T be any fragment of arithmetic (it can be even the set of all true sentences in the standard model). Let t be a closed term whose value m is so large that no proof of size m can be ever constructed. Note that t can be quite simple, say 2^100. Extend T to T' by adding axioms
> I(0), I(x) → I(S(x)), ¬I(2^0_t).
> Clearly T' is not consistent. We shall show, however, that there is no feasible contradiction in T'.
> Suppose we can derive a contradiction in T' of size less than n. Then, by the bound on cut-elimination, there is a cut-free proof of contradiction of size less than 2^0_n. This means that we have such a proof of → ¬⋀T_0, for a finite fragment T_0 of T'. Let T_1 be a Skolemization of T_0. Then the proof of → ¬⋀T_1 is at most polynomially larger than 2^0_n (since each sentence has a polynomial size proof from its Skolemization). Thus by taking m, hence also t, only slightly larger than n, we get an upper bound 2^0_m to the open theory T_1. Then we use the same "interpretation" argument as in the lower bound proof above to show that such a proof cannot exist.
> Let us note that we can add also other closure properties such as I(x) ∧ I(y) → I(x + y) and the same for multiplication, if we take t a little larger, since we can interpret such a theory in T' using small formulas and short proofs (see 3.5).

The non-feasible number here is NOT 2^100. It is 2^0_t with val(t) = m = 2^100: a tower of 2^100 twos. The statement is: a contradiction of size < n needs m not much larger than n, i.e. the tower height of the forbidden number must be below about the size of the proof. Read with Theorem 5.2.3 and 3.4.1 this is tight up to a polynomial: ¬I(2^0_m) is refuted in size polynomial in m. For a forbidden number of fixed small tower height, such as 2^1000 (between 2^0_5 = 65536 and 2^0_6 = 2^65536), this section gives no lower bound beyond a constant, and Theorem 3.4.1 gives a short refutation, provided the theory has + and 2^x as function symbols with the recursion axioms.

### Finite consistency statements (Section 6)

Binary numerals n̲ (6.1.1). "φ polynomially numerates R in T" (6.1.3). **Theorem 6.1.4**: R is NP iff R is polynomially numerable in Q. **Lemma 6.1.5**: for bounded φ(x), IΔ_0 + Exp ⊢ ∀xφ(x) implies Q ⊢ φ(n̲) by a proof of length ≤ p(log n). Con_T(x) ≡_df ¬Pr_T(x, ⌜0 = 1⌝), "the consistency of T up to the length x"; Pr_T(n, ⌜φ⌝) formalizes ‖φ‖_T ≤ n (size).

**Lemma 6.2.1.** If for every n and φ of length ≤ log n, ‖φ‖_T ≤ n implies ‖Pr_T(n̲, ⌜φ⌝)‖_T ≤ f(n), provably in T, then n = O(f(‖Con_T(n̲)‖_T)).

**Theorem 6.2.3** ("Friedman [1979], Pudlák [1986]"). "Let T be a sufficiently strong fragment of arithmetic axiomatized by an NP set of axioms. Then there exists ε > 0 such that for all n, ‖Con_T(n̲)‖ > n^ε." "The best lower bound has been proved in Pudlák [1987]. In that paper we considered first order logic augmented with Rosser's C-rule [...] For such a calculus we obtained a lower bound Ω(n/(log n)²)."

**Theorem 6.3.2** ("Pudlák [1986]"). "Let T be a sequential theory axiomatized by a finite set of axioms. Then ‖Con_T(n̲)‖_T = n^{O(1)}." Extended to PA and ZF (schemas). "for finitely axiomatized sequential theories it is possible to improve the bound to O(n)" (truth definition for depth d has proofs of size O(d²); by 4.2.5 a proof of length n has depth O(√n)).

**Lemma 6.3.3.** "Suppose T ⊇ Q and ψ(x) is a formula such that T proves ψ(0) ∧ ∀x(ψ(x) → ψ(S(x))). Then ‖ψ(n̲)‖_T = O((log n)²)." Proof: shorten ψ to a subcut closed under + and · ("This is more technical for Q alone, so we refer the reader to Nelson [1986]"), then prove it for the O(log n) subterms of the binary numeral.

Applied to a feasibility predicate: in any T ⊇ Q, any inductive ψ, including a new predicate symbol F with F(0) and F(x) → F(Sx) as axioms, satisfies ψ(n̲) by a proof of SIZE O((log n)²). For n = 2^1000 that is (log n)² = 10^6 times the lemma's unspecified constant. No + or · closure of F is assumed; Q's + and · on the whole universe suffice.

**Corollary 6.4.1** ("Pudlák [1985]"): for T ⊇ Q consistent with NP axioms, (1) for every cut I in T, T + ∃x(I(x) & ¬Con_T(x)) is consistent; (2) for bounded δ true at all n there is k with T + ∃x(δ(x) & ¬Con(x^k)) consistent.

6.5: the upper and lower bounds are close enough that Theorem 3.2.3's O(n²) cannot be improved to o(n²/(log n)²) and the O(√n) depth bound cannot be improved to o(√n / log n).

### Speed-up (Section 7)

**Theorem 7.1.1** (Ehrenfeucht-Mycielski 1971): if T + ¬α is undecidable there is no recursive f with ‖φ‖_T ≤ f(‖φ‖_{T+α}) for all φ provable in T. **Theorem 7.1.3** (Statman 1981, Buss 1994), number of steps: for T axiomatized by finitely many schemas and α undecided, there are an infinite set Φ and a k with T + α ⊢_{k steps} φ for all φ ∈ Φ and no m with T ⊢_{m steps} φ for all φ ∈ Φ.

**Theorem 7.2.2.** For f provably total increasing recursive with polynomially numerable graph there is δ > 0 with ‖Con_T(f(n))‖_T ≥ f(n)^δ, while ‖Con_T(f(n))‖_{T+Con_T} = O(log n) and ‖Pr_T(⌜Con_T(f(n))⌝)‖_T = O(log n).

**Theorem 7.2.4** (Hájek, Montagna, Pudlák 1993). "Let T = IΔ_0 + Ω_1. Then (1) ‖Pr_T(⌜∃y(y = 2_{2^n})⌝)‖_T = n^{O(1)}; (2) ‖∃y(y = 2_{2^n})‖_T = Ω(2^n)" [2_n = 2^1_n, the stack of n 2's; the second bound's Ω and the exact subscripts are damaged in the text layer and were not checked against a render].

**Lemma 7.3.1** ("due to Solovay (unpublished); a similar construction was considered by Vopěnka (unpublished)"). "There is a cut I(x) in GB such that GB ⊢ ∀x(I(x) → Con_ZF(x))." **Theorem 7.3.2** (Pudlák 1986): ‖Con_ZF(2^0_n)‖_GB = n^{O(1)}; ‖Con_ZF(2^0_n)‖_ZF ≥ (2^0_n)^ε. "A more precise computation gives a bound ‖Con_ZF(2^0_n)‖_GB = O(n²) [...] An upper bound [on the speed-up] 2^0_{O(√n)} complementing the above result was proved by Solovay [1990]" (reference: R. M. Solovay, "Upper Bounds on the Speedup of GB over ZF", preprint).

### On Solovay

Every attribution to Solovay in this chapter is "unpublished": Theorem 3.2.3 (short formulas without ≡), the construction (17)-(18) (p. 562), Lemma 7.3.1 (cut in GB), plus the 1990 preprint. No letter or manuscript is cited for the cut-shortening. Section 11 (p. 628-629) credits Parikh 1971 with "theories which are inconsistent but are consistent for practical purposes" and lists for Orevkov: [1982] (the paper in `33-orevkov-1982.md`), [1986] upper bounds, [1987a,b], "[1990] Correctness of short proofs in theory with notions of feasibility, COLOG-88, LNCS 417, pp. 242-245", and the monograph [1993] (AMS Transl. Math. Monographs 128). Also "Yu. V. Gavrilenko [1984] Monotone theories of feasible numbers, Doklady Akademii Nauk SSSR 276, pp. 18-22" and Dragalin [1985]. None of these was obtained.

### Appendix: the Solovay source itself (1976 letter to Hájek)

The cut-shortening that Pudlák, Nelson, Buss, Carbone and Paris-Dimitracopoulos attribute to "Solovay, unpublished" is in: R. M. Solovay, "Interpretability in set theories", letter to P. Hájek, 17 August 1976, 16 handwritten pages, scanned from Hájek's archive (file created October 2007, updated June 2022 by Z. Haniková, D. Harmancová, V. Švejdar), https://www.cs.cas.cz/~hajek/RSolovayZFGB.pdf. Saved as `/Users/ember/paperbin/solovay1976-interpretability-in-set-theories-letter-to-hajek.pdf`; the `.txt` holds only the typed cover page plus my hand transcription of the passage below. I read all 16 letter pages from 80 dpi renders. I located it through one web search; that this is the letter Pudlák and Nelson mean is my identification (Švejdar 2007 says the method "was invented by R. Solovay in the unpublished [letter]").

The letter proves: there is a Π⁰₁ sentence Φ with ZF + Φ not interpretable in ZF and GB + Φ interpretable in GB. Working in GB + ¬Φ + V=L, n_0 is the least level at which Φ is "proved" (a Herbrand-style propositional notion, section 3), and I_0 = {j : (∃Z)Tr(j, Z)} is the collection of j for which a partial satisfaction class exists; I_0 is closed under successor (section 6, item 3) and 2^{n_0} ∉ I_0 (section 7). Then, letter pp. 11-13, verbatim:

> 8. Our next goal is to define a collection I of integers with the following properties: 1) 4 ∈ I. 2) Let z ∈ I. Let log₂ x ≤ (log₂ z)². Then x ∈ I. 3) n_0 ∉ I.
> (I is, like I_0, a definable collection of integers but not a set.) It follows from 1), 2) that I contains all the standard integers and is closed under +, ·, is an initial segment of the integers. Finally, x ∈ I implies x^{log₂ x} ∈ I.)
> Let I_1 = {m : (∀n ∈ I_0)(m + n ∈ I_0)}. Then I_1 ⊆ I [sic; I_0], and I_1 is an initial segment of the integers closed under +.
> Let I_2 = {m : 2^m ∈ I_1}. Then I_2 is closed under +1, is an initial segment of I_0 and does not contain n_0.
> Repeat the process by which I_2 was obtained from I_0 three times, getting I_8 such that I_8 is an init. seg. of ω, closed under +1, and such that x ∈ I_8 → 2^{2^{2^x}} ∈ I_2. Let I = {z : (∃x ∈ I_8) z ≤ 2^{2^{2^x}}}. Then I has the stated properties.

That is the whole of it: I_1(m) ≡ ∀n(I_0(n) → I_0(m + n)) is Pudlák's (17), I_2(m) ≡ I_1(2^m) is (20), and the final I is 3.5's σ_n. No proof lengths are discussed in the letter; the application to short proofs of I(2_k) is later (Pudlák 1986 Lemma 2.2, Nelson 1986 ch. 5 and 18). The ambient theory is GB, where +, · and 2^m on ω are available with all their properties; the reduction of the needed arithmetic to Q is Nelson's and Wilkie's later work. The related letter "On interpretability in Peano arithmetic" (31 May 1976, https://www.cs.cas.cz/~hajek/RSolovayIntpPA.pdf) was not fetched or read. Solovay's "Upper bounds on the speedup of GB over ZF" (preprint, 1990) and any Solovay note specifically about "a feasible proof of F(2_n)" were not found; Carbone's "construction due to Solovay" (her 4.2) gives no reference.

## What is unclear or disputed

- In 5.3 the step "there is a cut-free proof of contradiction of size less than 2^0_n" quotes the cut-elimination bound as a tower of height n in the size n; Corollary 5.2.2 as printed gives height O(|φ|·√n), with an unspecified constant. The argument is a sketch ("only slightly larger"); no explicit function relating m and n is given.
- "t can be quite simple, say 2^100" is easy to misread as "the non-feasible number is 2^100". It is the height of the tower.
- 5.3 says T may be "any fragment of arithmetic (it can be even the set of all true sentences in the standard model)" and that closure of I under + and · can be added "if we take t a little larger". Whether induction axioms of T may mention I is not said; in the argument T_0 is Skolemized and the interpretation of I as an initial segment {0..i_0} must satisfy all axioms, so axioms of T must be I-free (as in Parikh).
- Theorem 5.2.3's lower bound counts proof-lines of a cut-free proof; the upper bound counts size with cut. The with-cut proof uses formulas φ_n of quantifier depth growing linearly in n. Nothing is said about proofs with cuts of bounded depth d (Theorem 5.2.1 read backwards gives a tower of height about n/O(d) only as an upper bound on what cut elimination costs, not a lower bound for depth-d proofs of ψ_n).
- Misprints in the preprint: "x + 0 = 0" (p. 562), "x + S(x) = S(x + y)" (p. 575), two axioms numbered (5.1) on p. 553.
- "Sufficiently strong fragment of arithmetic" in 3.4.1, 6.2.1, 6.2.3, 7.2.2 is not defined.

## What a kernel that counts should take from it

- Vocabulary to adopt as is: ‖φ‖_A (minimal size), A ⊢_n φ (size ≤ n), A ⊢_{n steps} φ (lines ≤ n), tree-proof versus sequence-proof, depth dp. For size with cut, tree versus sequence is polynomial (Theorem 4.1); for steps it is not known to be. "Derivable in ≤ k steps" is undecidable for a sequent calculus with function symbols (Theorem 4.3.5), so the kernel's judgement must be about a given derivation object, or must be the size judgement.
- The benchmark theory is A of p. 575: 0, S, +, 2^x, five equations, I(0), I(x) → I(S(x)). Targets: (a) Claim 5.2.5 as a checked lemma: any Herbrand proof of I(t) uses at least val(t) instances of I(x) → I(S(x)); the proof is a one-line countermodel and should be the first lower bound formalized. (b) the Solovay derivation of I(E^n(0)) for n = 1..6 with exact size, using ψ(x) = ∀z(φ(z) → φ(z + x)) and φ_1(x) = ψ(2^x); naively the formulas double at each level (size about 2^n), and Theorem 3.2.3's ψ_n(a, y) encoding is what brings them to O(n). Both variants should be built and measured.
- Lemma 6.3.3 is the sharpest statement against a naive feasibility kernel: over Q, with F(0) and F(x) → F(Sx) and no other assumption on F, F(n̲) has a proof of size O((log n)²). So for θ = 2^1000 as a binary numeral or as a term 2^1000 with Q available, a contradiction of size c·(1000)² exists, c the unspecified constant of the lemma, unless the kernel forbids F inside quantified cut formulas. Reproduce this derivation; it is the answer to the repository's starting point 6 ("how short can it get").
- The three restrictions under which a lower bound of order val(θ) survives, each visible in this chapter: no cut (5.2.5); no function symbols + / · / 2^x with their recursion equations in the language (the construction (17)-(20) needs them); or bounded quantifier depth of formulas containing I (then the tower height reachable is bounded by the depth). A kernel should make each a parameter of the judgement.
- Con_T(n̲) with binary n and size measure: lower bound n^ε (6.2.3), upper bound n^{O(1)}, O(n) for finitely axiomatized sequential T. This is the form of "consistent for all proofs shorter than n" that is a theorem; it applies to consistent T. For the inconsistent feasibility theory the analogous true statement is 5.3: shortest contradiction ≥ roughly the tower height of θ.
