# Orevkov 1990, "Correctness of short proofs in theory with notions of feasibility"

**Citation.** V. P. Orevkov, "Correctness of short proofs in theory with notions of feasibility", in P. Martin-Löf, G. Mints (eds.), *COLOG-88: International Conference on Computer Logic, Tallinn, USSR, December 12-16, 1988, Proceedings*, Lecture Notes in Computer Science 417, Springer, 1990, pp. 242-245. DOI 10.1007/3-540-52335-9_57.
**Text.** PARTIAL. `/Users/ember/paperbin/orevkov1990-correctness-of-short-proofs-in-theory-with-notions-of-feasibility-preview-pp242-243.pdf` (+ `.txt`): the publisher's two-page preview (`https://page-one.springer.com/pdf/preview/10.1007/3-540-52335-9_57`), pp. 242-243 of 242-245. Typewritten camera-ready text; the text layer is letter-spaced and loses all sub/superscripts, so both pages were read from page images. The full chapter is paywalled; sci-hub mirrors did not have it; the whole-volume file on Library Genesis (md5 `4e96cca4374e02a141be087fb75c9adf`, djvu) could not be downloaded (the download hosts returned HTTP 504 on every attempt on 2026-11-27).
**Read.** Pp. 242-243 in full: the theory, the complexity measure, Theorem 1, Lemma 1, Lemma 2, and the first lines of Lemma 3. Pp. 244-245 NOT read: the rest of Lemma 3, the second result, the bibliography. For those pages the only information here is V. Yu. Sazonov's zbMATH review (Zbl 0738.03024), quoted and labelled as such.

## What it says

### Stated aim (p. 242)

> "The present work is a strengthening and generalization of results of Dragalin [1], Gavrilenko [2], Parikh [7] in various directions. We consider the predicate calculus with equality. We get more simple bounds on the complexity of proofs, namely, our bounds depend essentially only on the number of those members in a deduction under consideration which contain the symbol of feasibility, and do not depend on the complexity of formulas in this deduction."

### The theory T_θ (pp. 242-243), verbatim

> "1. Let T be an arbitrary theory, containing Peano's arithmetic PA (in the language with =, <, 0, ', + and *). Let θ be some fixed variable free term. T_θ is obtained by adding a new one-place predicate symbol F and the following postulates:
> A. Classical or intuitionistic Hilbert-type system for first-order predicate calculus with equality (in the language with F).
> B. All non-logical axioms of T (in the language without F).
> C. Special axioms:
> 1) F(0),
> 2) ∀x(F(x)->F(x')),
> 3) ∀xy(F(x)->(F(y)->F(x+y))),
> 4) ∀xy(F(x)->(F(y)->F(x*y))),
> 5) ∀xy(x<y->(F(y)->F(x))),
> 6) ¬F(θ).
> We suppose that our Hilbert-type system contains the rule Gen:
> A(x) / ∀xA(x),
> the predicate axioms
> ∀xA(x)->A(t), A(t)->(Ex)A(x),
> ∀x(C->A(x))->(C->∀xA(x)), ∀x(A(x)->C)->((Ex)A(x)->C),
> where the variable x do not occur free in C, and the axioms for equality
> ∀x(x=x), ∀xy(x=y->(A(x)<->A(y)))."

Points to register: θ is a closed term in 0, ', +, * only (no exponentiation symbol, so a huge θ is itself a long or deeply nested term); induction axioms of T are for F-free formulas only (B); the equality schema is for all A, including A containing F; the propositional part of the Hilbert system is not listed.

### The measure and Theorem 1 (p. 243), from the page image

> "Let D be a derivation in T_θ which is written in linear form. Denote by l_F[D] the number of different formulas containing F in D. The function 2^n_i is defined by the recursion equations 2^{n+1}_0 = n+1 and 2^n_{i+1} = 2^(2^n_i).
> Theorem 1. Let D be a derivation in T_θ of the formula A, A does not contain F and n = l_F[D]. If
> T |- 2^{2n+9}_{3n+4} < θ
> then
> T |- A.
> This theorem is an immediate consequence of the lemma below."

So 2^n_i is the tower of i twos topped by n (2^n_0 = n). A step is a line of a linear (sequence-form, not tree-form) Hilbert derivation; the measure counts distinct formulas that contain F; lines without F are free, and a repeated F-formula is counted once. The hypothesis is provability in T of the closed inequality, not its truth. The bound: θ must exceed a tower of height 3n+4 with 2n+9 on top.

"Correct" means: F-free theorems of T_θ with such derivations are already theorems of T. Taking A to be 0 = 1 (my instance): if T is consistent and T proves 2^{2n+9}_{3n+4} < θ, no derivation of 0 = 1 in T_θ has only n distinct F-formulas.

### The lemmas (p. 243)

> "2. Let D be derivation free [sic] in the Gentzen-type variant of T_θ. A logical inference L in D is called F-inference if the principal formula of L contains F. A cut in D is called F-cut if the cut formula contains F. Denote by h_F[D] the maximum number of inferences of F in a branch of D (maximum over all branches). D is said to be F-regular if in any branch of D every logical inference above a propositional F-inference is a propositional F-inference.
> Lemma 1. Let D be a derivation in T_θ of the formula A, n = l_F[D] and Γ be the list of non-logical and special axioms occurring in D. Then there is a F-cut-free derivation tree D' of the sequent Γ=>A such that
> h_F[D'] ≤ 2^{2n+9}_{3n+1}
> Lemma 2. Let D be a F-cut-free derivation tree of the sequent Γ=>A in the Gentzen-style variants of T_θ, where Γ is list of non-logical and special axioms, and A does not contain F. There is a F-cut-free F-regular derivation tree D' of Γ=>A such that
> h_F[D'] ≤ 2^{h_F[D]}
> Lemma 3. Let Σ be a list of atomic formulas, t be a term and Γ be a list of substitution instances of formulas
> (F(x)->F(x')), [...]"

(p. 243 ends there.)

How the proof goes, as far as the two pages show: translate the Hilbert derivation into a sequent derivation and eliminate only the cuts on formulas containing F, bounding the F-height of the result by a tower of height 3n+1 (Lemma 1); permute to put quantifier inferences below the propositional F-inferences at exponential cost (Lemma 2); Lemma 3 evidently handles the remaining quantifier-free F-part, where a chain of instances of the closure axioms cannot connect F(0) to F(θ) unless the instances are numerous enough. Three more exponentials (3n+1 to 3n+4) come from Lemmas 2 and 3. Cuts on F-free formulas, including induction, are left in place, which is why the bound is independent of the F-free part of the derivation. This is my reconstruction from the statements; the proof text of Lemma 3 was not read.

### The second result (not read; from the zbMATH review)

V. Yu. Sazonov, Zbl 0738.03024, secondary source, quoted:

> "The first result of the paper uses as the complexity measure of derivations of A in T[t] only the number of different formulas involving F. The second result for the case T = PA uses simultaneously the following measures: (1) the maximal number of occurrences of the main variable in any induction axiom, predicate axiom, and equality axiom in the derivation, (2) the total number of formulas in the derivation, and (3) the maximal depth of terms in A. In this case the above mentioned exponential tower proves to be unusually low, in fact, of a fixed number of stages. Unfortunately, the author gives no comment on the reason for this phenomenon. No proofs, except some lemmas, are presented."

The exact statement of the second theorem is not available to me.

### Comparison with Parikh 1971 and Dragalin 1985

Parikh's Theorem 2.2a/2.2b (JSL 36, pp. 499-501; read from `/Users/ember/paperbin/parikh1971-existence-and-feasibility-in-arithmetic.txt`, OCR, so the constants below should be checked against the Parikh note): T ⊇ PA+ (symbols for all primitive recursive functions); axioms F(0), F(x) → F(S(x)), x = y → (F(x) → F(y)), F(x) ∧ y < x → F(y), ¬F(θ); logic with only the axioms A(t) → (∃x)A(x) and existential generalisation; proofs in tree form. Measures: k = number of axioms A(t) → (∃x)A(x) with F in A; r = the largest number of quantifiers in such an A; n = number of occurrences of F(x) → F(S(x)). Bound: value of θ greater than n · e*(r, ½k(k+1)), where e*(r, ·) is the r-fold iterate of 2^x; with closure under + and · added (2.2b), greater than e*(2, e*(r, ½k(k+1)) · n). Method: Hilbert-Bernays first ε-theorem.

| | Parikh 1971 | Dragalin 1985 (per abstract and zbMATH review) | Orevkov 1990, Theorem 1 |
|---|---|---|---|
| base language | all p.r. function symbols | p.r. function symbols; any T with a number sort | 0, ', +, * only |
| F closed under | S (2.2a); S, +, · (2.2b) | S and a chosen finite set of p.r. functions; several predicates D_i | ', +, * |
| derivation format | Hilbert, tree form, ∃ only | tree form | Hilbert with Gen, linear form; classical or intuitionistic |
| what is counted | k, r, n as above | v(π) = number of formula occurrences in the tree | n = number of distinct formulas containing F |
| tower height | r (quantifier count of F-formulas) | 39·v(π), base 4 | 3n+4, base 2, top 2n+9 |
| depends on formula complexity | yes (r) | no | no |
| method | ε-substitution | cut elimination | elimination of F-cuts only |

Orevkov's count is the smallest of the three as a measure (F-free lines are free, repeats are free, DAG-like sharing is allowed by the linear form), but the tower height grows linearly in it. Parikh's tower height is the quantifier complexity r, which can stay bounded while the proof grows; then Parikh's tower has bounded height and his bound is far smaller. Neither result subsumes the other.

## What is unclear or disputed

- **Half the paper is unread.** Lemma 3, the second theorem, and the references [1], [2], [7] as printed. Everything said above about pp. 244-245 comes from Sazonov's review.
- **No proofs.** By the review, "No proofs, except some lemmas, are presented". Theorem 1 "is an immediate consequence of the lemma below" and the lemmas shown are stated without proof on p. 243.
- **The definition of 2^n_i is printed as "2^{n+1}_0 = n+1"**, which leaves 2^0_0 undefined; read as 2^n_0 = n.
- **"derivation free in the Gentzen-type variant"** (p. 243) is garbled English; probably "a derivation tree". "inferences of F" is evidently "F-inferences".
- **The Gentzen-type variant of T_θ is not defined** on the pages read, in particular how the non-logical axioms and induction enter (the sequent is Γ ⇒ A with Γ the list of axioms used, so axioms are antecedent formulas and F-free cuts remain).
- **Hypothesis is provability, not truth.** "T |- 2^{2n+9}_{3n+4} < θ". Since θ is a closed term in +, *, and the tower is not a term of the language, the inequality must be expressed through a formula defining the tower; the paper (pages read) does not say how. For T ⊇ PA and a true closed Σ_1 statement provability holds, but the length of that T-proof is not controlled.
- **Sazonov's review has a slip:** it says the theory has "the axiom F(t) for some closed term t". The paper has ¬F(θ).
- **Citation slip propagated in the literature.** A search-result snippet of this chapter's reference list gives Dragalin's paper as "Lect. Notes Comp. Sci. (1985), v.108, 58-79"; the volume is 208. Pudlák's "On the lengths of proofs of consistency" reference list carries the same "volume 108". (Both seen only in search snippets of the publisher's pages, not in the documents.)
- **Against the usual secondary account.** The common summary "the contradiction in the theory of feasible numbers needs a proof about as long as θ" is not what any of these theorems says. The theorems bound θ from below by a tower in a count of the proof; equivalently a contradiction needs a count of order log* θ (Orevkov: at least about (log* θ)/3 distinct F-formulas). With cut and quantifiers the inconsistency of T_θ is reachable in far fewer than θ steps; the README sentence "only by a derivation with more than 2^1000 steps" is true only for a cut-free or quantifier-free notion of derivation.

## What a kernel that counts should take from it

- **A measure to implement exactly:** for a derivation as a sequence (DAG) of formulas, l_F = the number of pairwise distinct formulas in it that contain the predicate F. Report it next to the line count and next to Parikh's (k, r, n).
- **Judgement:** `T_θ ⊢[l_F ≤ n] A`, A F-free. Theorem 1 as a kernel-checkable implication: from such a derivation and a T-proof of tower(3n+4, 2n+9) < θ, produce a T-proof of A. For small n and T = Q or IΔ_0 + exp this conversion is a program whose output can be checked; the paper gives no explicit algorithm on the pages read, only the three lemmas.
- **Numbers to check.** Write tower(i, n) for 2^n_i. With n = 1 the threshold is tower(7, 11), seven twos topped by 11. For θ = 2^1000 (not a term of Orevkov's language, but as a value): tower(5, 0) = 65536 < 2^1000 < tower(6, 0) = 2^65536, so Theorem 1 gives nothing for θ = 2^1000 at any n ≥ 0 (it would need tower(3n+4, 2n+9) < 2^1000, false already for n = 0 since tower(4, 9) = 2^(2^(2^512))). The theorem is about θ of tower size. Sazonov's 2^1000 result needs a different argument and a different measure; see that note.
- **The search from the other side (README item 6).** The matching upper bound is the test: find a derivation of 0 = 1 in T_θ for θ = tower(h, 0), written with nested abbreviating predicates (F_1(x) := ∀y(F(y) → F(y+x)), and so on), and count its distinct F-formulas. Theorem 1 says the count n must satisfy tower(3n+4, 2n+9) ≥ tower(h, 0), so n is at least about (h − 4)/3 up to a log* term; the standard speed-up construction should achieve O(h). The gap between h/3 and the constant achieved is a concrete thing to measure.
- **Design consequence.** Orevkov eliminates only cuts on F-formulas and leaves F-free cuts alone. A kernel can price cuts by whether the cut formula contains the feasibility predicate, and leave the base theory's reasoning (including induction on F-free formulas) unpriced. Lemma 2's F-regularity (all logical inferences above a propositional F-inference are propositional F-inferences) is a normal form the kernel could check.
- **Linear versus tree form matters.** Orevkov counts distinct formulas in a sequence; Dragalin and Parikh count in trees. Converting a DAG to a tree can cost an exponential, so the kernel must fix which one its `k` means before any of these bounds is entered.
