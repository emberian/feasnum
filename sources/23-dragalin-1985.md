# Dragalin 1985, "Correctness of inconsistent theories with notions of feasibility"

**Citation.** A. G. Dragalin, "Correctness of inconsistent theories with notions of feasibility", in A. Skowron (ed.), *Computation Theory: Fifth Symposium, Zaborów, Poland, December 3-8, 1984, Proceedings*, Lecture Notes in Computer Science 208, Springer, 1985, pp. 58-79. DOI 10.1007/3-540-16066-3_7. zbMATH Zbl 0604.03019.
**Text.** PARTIAL. `/Users/ember/paperbin/dragalin1985-correctness-of-inconsistent-theories-with-notions-of-feasibility-preview-pp58-59.pdf` (+ `.txt`): the publisher's two-page preview (`https://page-one.springer.com/pdf/preview/10.1007/3-540-16066-3_7`), pp. 58-59 of 58-79. Typescript with handwritten-style script letters; the text layer loses every formula, so both pages were read from page images. The full chapter is paywalled; no sci-hub mirror had it; the two whole-volume files on Library Genesis (md5 `ca68e9c6a5dd7545a00bdcf2146bf860` djvu, `40914a8f9001a686cbdc4f6840b5147b` pdf) could not be downloaded on 2026-11-27 (the download hosts answered HTTP 504 to every attempt).
**Read.** Pp. 58-59 in full: introduction, the base theory, the theory T_m Q with its axioms, the functions I and M. Pp. 60-79 NOT read: the definition of the deduction format, the main theorem, its proof, remark 5.5, applications, bibliography. The theorem below is quoted from the unsigned zbMATH review, a secondary source that states it for an example instance; it is labelled wherever used.

## What it says

### Introduction (p. 58), verbatim

> "We investigate theories with notions 'infinitely large' and respectively 'feasible' numbers of various orders. These notions are inconsistent in a certain sense, so our theories turn out to be inconsistent in an exact sense. Nevertheless, we show that by the short proofs in these theories we get true formulas.
> Our feasible numbers form on the one hand, infinite set and, in particular, these area is closed relatively (x + 1) operation, but, on the other hand, all of them are less than a concrete natural number. Such theories seems to be usefull in various fields of mathematics and, first of all for development of non-standard analysis on constructive ground, in foundations of mathematics for constructing models of set theory in arithmetic, for constructive investigations in non-standard model theory."

On predecessors (p. 58):

> "The idea of using of (inconsistent) notion of feasible natural number is not at all new. It is traced, for example, in philosophical works of Poincare [1] and Bernays [2], and in some more concrete way, in van Dantzig [3] and Yessenin-Volpin [4], [5]. A first precise proof-theoretical result about relative correctness of an inconsistent theory with feasible numbers was given by Parikh [6]. This result was recently refined by my post-graduate Yu. Gavrilenko (unpublished), who considered, in particular, theories with many feasibilities.
> The present work is a strengthening and generalization of Parikh and Gavrilenko results in various directions. We use cut-elimination technique insted of Ackermann's ε-substitution method, used by Parikh and Gavrilenko. Moreover, utilizing one idea of Orevkov [7] we get more simple bounds, namely in the main theorem below our bounds depend essentially only on number of members in a deduction considered and do not depend on the complexity of formulas in a deduction."

(The numbered references are on p. 79, not read; [7] is presumably Orevkov's 1979 paper on lower bounds for cut elimination.)

### The base theory (pp. 58-59)

> "Let T be an arbitrary theory, containing the Peano's arithmetic PA. In fact, it must contain rather modest portion of PA. Namely, it is sufficient if closed numerical equalities and inequalities needed would be provable or refutable in T. For example, Peano arithmetic, second order arithmetic, Zermelo-Fraenkel set theory can be choosen as T. For simplicity of analysis (cf. remark 5.5. below) we suppose, that our theory T contains a special sort of variables x, y, z, ... for natural numbers and functional symbols f, g, h, ... for all desired primitive recursive functions. Let Sx is a formal term for (x+1)-function."

### The theory T_m Q (p. 59), from the page image

> "Let us fix a finite (maybe empty) set Q of primitive recursive functions and a finite sequence m of natural numbers
> 0 = m_0 < m_1 < ... < m_p.
> Next we add to T some new one-place predicate symbols
> 𝒟_0(x), 𝒟_1(x), ..., 𝒟_{p-1}(x).
> One can read 𝒟_i(x) as 'x is feasible number of order i'.
> Let us consider a new axiomatic theory T_m Q in a language with 𝒟_i and with the following postulates:
> A. Classical first-order logic (in language with 𝒟_i).
> B. All non-logical axioms of T. Note, that all such axioms are closed formulas without 𝒟_i-s.
> C. Special axioms (for every i = 0, ..., p − 1):
> 1) x = y ∧ 𝒟_i(x) ⊃ 𝒟_i(y);
> 2) x < y ∧ 𝒟_i(y) ⊃ 𝒟_i(x);
> 3) 𝒟_i(x) ⊃ 𝒟_i(Sx);
> 4) 𝒟_i(x_1) ∧ ... ∧ 𝒟_i(x_n) ⊃ 𝒟_i(f(x_1, ..., x_n)), for every f ∈ Q;
> 5) 𝒟_i(m_i) ∧ ¬𝒟_i(m_{i+1}).
> The formulation of T_m Q is finished.
> Evidently, theory T_m Q is inconsistent."

So each 𝒟_i is a cut containing m_i, closed under successor and under the functions of Q, and excluding m_{i+1}. With p = 1 and Q = ∅ this is Parikh's theory T1 with θ = m_1. With p > 1 the number m_{i+1} is "infinitely large" for order i and feasible for order i+1. Induction and all other schemata of T are for 𝒟-free formulas only (B).

The auxiliary functions (p. 59):

> "Let us fix a monotone increasing primitive recursive function I(m) such that
> (i) n < I(n);
> (ii) x_1, ..., x_k ≤ n ⇒ f(x_1, ..., x_k) ≤ I(n), for every f ∈ Q.
> Specifically, if Q = ∅, it is possible to choose I(n) = n + 1.
> Further, we define M(u, n) by iteration:
> M(0, n) = n, M(u + 1, n) = I(M(u, n))."

P. 59 ends here.

### The main theorem (NOT read in the paper; from the zbMATH review Zbl 0604.03019)

The review states the result for the instance T = PA with primitive recursive function symbols, p = 2 (m a triple 0 = m_0 < m_1 < m_2, predicates 𝒟_0, 𝒟_1), closure axiom "𝒟_i(x) ∧ 𝒟_i(y) ⊃ 𝒟_i(x+1) ∧ 𝒟_i(x+y) ∧ 𝒟_i(x·y) ∧ 𝒟_i(x^y)", and I chosen with "x, y ≤ n ⇒ x+1, x+y, x·y, x^y ≤ I(n)". Then, quoting the review:

> "let be exp_t(n,0) = n, exp_t(n,i+1) = t^{exp_t(n,i)}, Exp_t(n) = exp_t(n,n).
> We write our formal deductions as trees. Let v(π) be the number of (occurrences of) formulas - members of a deduction π.
> Theorem. Let π be a deduction of a formula A in T_m which does not contain any 𝒟_i's. Let us suppose further that m_{i+1} > M(Exp_4(39v(π)), m_i) for i = 0,1. Then a T-deduction for A can be constructed.
> The proof is based on some analysis of a sequent variant of T_m."

And on generality: "more than one feasibility notion can be used, bounds depend essentially only on the number of members in a deduction considered and do not depend on the complexity of the formulas in a deduction, the results are applicable for every theory with natural number notion, not only for arithmetic."

Reading of the bound (mine). Exp_4(n) is a tower of n fours with n on top. The condition says: m_{i+1} is not reachable from m_i by Exp_4(39·v(π)) applications of the majorant I. For Q = ∅, I(n) = n+1 and M(u, n) = n + u, so the condition is

    m_{i+1} − m_i > Exp_4(39 · v(π)),

a tower of fours of height 39·v(π), where v(π) counts every formula occurrence in the tree-form deduction, whether or not it contains a 𝒟_i.

"Correct" means conservativity for short proofs: a 𝒟-free formula with a T_m Q-deduction this short has a T-deduction, and by the review's wording the T-deduction "can be constructed". With T sound, short deductions prove only true 𝒟-free formulas, which is the sense of "by the short proofs in these theories we get true formulas" (p. 58).

### Comparison with Parikh 1971

(Parikh read from `/Users/ember/paperbin/parikh1971-existence-and-feasibility-in-arithmetic.txt`, OCR; the statements agree with `10-parikh-1971.md`.)

| | Parikh 1971, Thm 2.2a / 2.2b | Dragalin 1985 (theorem per zbMATH review) |
|---|---|---|
| base theory | T ⊇ PA+ (all p.r. function symbols) | any T with a number sort deciding the needed closed (in)equalities; PA, Z_2, ZF named |
| predicates | one, F | p of them, 𝒟_0..𝒟_{p−1}, nested through m_0 < ... < m_p |
| closure | S (2.2a); S, +, · (2.2b) | S and any fixed finite set Q of p.r. functions, through a majorant I |
| logic and format | Hilbert, ∃-axioms and ∃-generalisation only, tree form | classical first-order logic; deductions as trees; proof via a sequent variant |
| counted | k = number of axioms A(t) → ∃xA(x) with F in A; r = max number of quantifiers in such A; n = number of uses of the closure axioms | v(π) = number of formula occurrences in the deduction |
| bound | value of θ > n · e*(r, ½k(k+1)); with +, ·: θ > e*(2, e*(r, ½k(k+1)) · n), e* the iterated 2^x | m_{i+1} > M(Exp_4(39 v(π)), m_i) |
| tower height | r | 39 · v(π) |
| method | first ε-theorem (ε-substitution) | cut elimination |

Dragalin trades precision for uniformity: one number v(π) instead of (k, r, n), no dependence on formula complexity, any finite family of closure functions, several levels. The price is a tower whose height is linear in the total size of the deduction, where Parikh's height is the quantifier complexity r of the F-instances and his dependence on the number of steps is polynomial (through ½k(k+1) at the top of the tower) and linear (through n). For a deduction with many steps and F-formulas of low quantifier complexity Parikh's bound is much smaller. Orevkov 1990 (see `24-orevkov-1990.md`) sharpens Dragalin's count to the number of distinct formulas containing F in a linear-form derivation, with tower height 3n+4.

## What is unclear or disputed

- **Twenty of twenty-two pages are unread.** In particular: the exact deduction calculus and what "member of a deduction" counts (the review says occurrences of formulas in a tree); whether the theorem in the paper is stated for general p and Q with the same constants 4 and 39 (the review gives an "example"); the content of remark 5.5 (what changes when T has no p.r. function symbols); the applications announced on p. 58 (constructive non-standard analysis, models of set theory in arithmetic); the reference list. This note must be redone from the full text when it is obtained.
- **The main theorem is quoted from a review, not from the paper.** The review is unsigned in the zbMATH record (it reads like an author's summary).
- **Truth versus provability of the side condition.** In the paper the m_i are natural numbers in the metatheory and the condition m_{i+1} > M(...) is a numerical fact; the axioms mention them through numerals or terms. How m_i enters the formal language (numeral, closed p.r. term) is on pages not read; with unary numerals the axiom 5) itself would be longer than any short proof, so presumably closed terms are intended, and then T must be able to evaluate them ("closed numerical equalities and inequalities needed would be provable or refutable in T", p. 58).
- **Typos in the printed text:** "these area is closed relatively", "usefull", "insted", "choosen".
- **Citation slip elsewhere.** Orevkov 1990 and Pudlák's "On the lengths of proofs of consistency" cite this paper as LNCS "v. 108" (seen in search-result snippets of their reference lists); it is volume 208.
- **Against the usual secondary account.** (a) Dragalin's theories are stated to be inconsistent and are meant to be used, with several orders of feasibility at once; this is a different object from "the consistent theory of a nonstandard cut". (b) As in Parikh and Orevkov, the guarantee is not "proofs shorter than θ are safe". It is "proofs whose size v satisfies Exp_4(39v) < m_{i+1} − m_i are safe": the safe size is of order log* of the gap. For a gap of 2^1000 the theorem says nothing: already exp_4(39, 2) = 4^(4^39) exceeds 2^1000. Any statement of the form "the contradiction needs more than 2^1000 steps" needs a restricted calculus (Sazonov) and is not a corollary of this theorem.

## What a kernel that counts should take from it

- **The theory to enter:** base T with a number sort, a finite list Q of function symbols, numbers 0 = m_0 < ... < m_p given as closed terms, predicates 𝒟_0..𝒟_{p−1}, and the five axiom schemes C.1-C.5 exactly as on p. 59. With p = 1, Q = ∅ this is the README's theory with θ = m_1.
- **Size measure:** v(π) = number of formula occurrences in a tree-form deduction. This is the coarsest of the measures in this group of papers and the easiest for a checker to report; report it together with Orevkov's l_F (distinct formulas containing the predicate, linear form) and Parikh's (k, r, n), since the three theorems are stated in three different measures.
- **Bound to check, successor-only case:** if π is a T_m∅-deduction of a 𝒟-free A and m_{i+1} − m_i > Exp_4(39·v(π)) for all i, then T ⊢ A. Kernel judgement: `T_m Q ⊢[v ≤ k] A` together with a side condition `gap_i > Exp_4(39k)` discharges to `T ⊢ A`.
- **Majorant as an interface:** the functions I and M(u, n) = I^u(n) give a uniform way to state "not reachable in u steps from m_i" for any closure family; a kernel can take I as a parameter with the two proof obligations (i) n < I(n), (ii) f(x̄) ≤ I(max x̄) for f ∈ Q.
- **Test cases.** (1) p = 1, Q = ∅, m_1 = a closed term with value above Exp_4(39·40) = Exp_4(1560): every deduction with v ≤ 40 of a 𝒟-free formula must be T-valid; in particular no deduction of 0 = 1 with at most 40 formula occurrences exists. (2) The other side: the shortest deduction of 0 = 1 in T_m∅ for m_1 = tower(h), found by search or by the nested-cut construction, compared with the lower bound v > h/39 that the theorem implies (up to the top-of-tower term). (3) Two levels: m_1, m_2 with 𝒟_0, 𝒟_1, a deduction that uses 𝒟_1(m_1) and ¬𝒟_0(m_1) together, to exercise the multi-level bookkeeping.
- **Constructivity.** The review says a T-deduction "can be constructed". If the full text gives the construction, it is a program from bounded T_m Q-deductions to T-deductions, and its output size is a second number worth measuring.
