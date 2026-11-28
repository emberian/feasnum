# Sazonov 1995, "On feasible numbers"

**Citation.** Vladimir Yu. Sazonov, "On feasible numbers", in D. Leivant (ed.), *Logic and Computational Complexity*
(LCC '94, Indianapolis), LNCS 960, Springer 1995, pp. 30–51. DOI 10.1007/3-540-60178-3_78. Extended version of the
abstract in JSL 57 (1) (1992) p. 331 (Logic Colloquium '89).
**Text.** `/Users/ember/paperbin/sazonov1995-on-feasible-numbers.pdf` (published, scan with OCR) and
`/Users/ember/paperbin/sazonov1995-on-feasible-numbers-author-version.pdf` (author's PostScript from
http://www.csc.liv.ac.uk/~sazonov/papers/lcc.ps, converted; clean text, ligatures "fi/ff" dropped by the extractor).
Slides of a 2007 talk on the same material: `sazonov2007-on-feasible-numbers-slides.pdf`.
**Read.** Full text of the author version; page numbers below are those of the published volume, located by matching
phrases in the published scan.

## What it says

### The claim against Parikh (§1, pp. 32–33)

Sazonov reads Parikh's theory as PA with F and the axioms 0 ∈ F, 1 ∈ F, closure under + and ·, downward closure, and
2_{2^1000} ∉ F (an exponential tower of height 2^1000), and summarises Parikh's theorem as:

> in any tree-like Hilbert-style proof in PA_F of the contradiction 0 = 1 the number of logical axioms
> A(t) ⇒ ∃xA(x) containing F or their quantifier complexity or the number of new F-axioms involved should be > 2^990.

He then says the tower is forced:

> The number 2_{2^1000} is too rough upper bound for feasible numbers and without essential changes of the above
> approach we cannot replace such upper bound in the last axiom of R. Parikh by 2_{1000} or even by 2^1000 … In fact, we
> can argue (by using the material of the next section) that provability of 2_{1000} ∈ F is in some exact sense
> inevitable here. So, even the intuitively true axiom 2^1000 ∉ F would be contradictory in PA_F.

(2_{1000} is the tower of height 1000; the extractor flattens the subscripts, the reading is fixed by "2^1000 ≪ 2_{1000}
≪ 2_{2^1000}" in the same sentence.)

### The short proof that 2_{1000} exists (§3, pp. 36–37)

Theory T: one unary function s, one ternary predicate R(x,y,z) read x + 2^y = z, no induction, two axioms

    R(x, 0, sx)
    R(x, y, z) & R(z, y, v) ⇒ R(x, sy, v)

Formulas E_0(x) := x = x, E_{i+1}(x) := ∃y ∈ E_i. R(0, x, y); N_0(x) := x = x,
N_{i+1}(x) := ∀y ∈ N_i ∃z ∈ N_i R(y, x, z).

> Theorem. T ⊢ E_1000(0) (i.e. T ⊢ "2_{1000} is a finite number").
> Proof. (Essentially due to V. P. Orevkov (1979); cf. also R. Statman (1978, 1979).) (p. 36)

N_i(0) is proved for each i (N_{i+2}(0) unfolds to the second axiom relativised to N_i), then N_i ⊆ E_i by induction on
i in the metatheory. He counts: "E_i(x) contains exactly 3 + 13i symbols", so E_1000(0) has 13003 symbols, while N_1000
written out "evidently should contain > 2^1000 symbols". So the proof as given is a metaproof using an abbreviation
N_i for formulas, and uses term abbreviation through ∃I followed by ∃E.

### The restriction (§3, pp. 38–41)

His diagnosis: an ∃I whose conclusion is the major premise of an ∃E lets a variable stand for a term; iterating this
is what manufactures large numbers. Three informal requirements:

> 1. Arbitrary explicitly fixed abbreviation mechanisms for formulas and proofs, but not for terms are allowed.
> 2. Only normal proofs are allowed.
> 3. The number of symbols in a proof should be (intuitively) feasible. (p. 40)

and then the weakened, operative one:

> ONLY NORMAL PROOFS WITH FEASIBLE TERM SIZE ARE ALLOWED.
> Here term size of a proof is defined as the maximum of the number of symbols in each term occurrence in the proof. No
> restriction is imposed on the number of term occurrences and on the length of proofs and formulas in this final
> requirement. (p. 41)

Notation Γ ⊢ⁿ_f A: there is a normal classical first-order natural deduction (Prawitz 1965; equivalently a cut-free
sequent derivation) of A from Γ with feasible term size. ¬A is A ⇒ ⊥, with classical reductio as the ⊥ rule.

The tool is a Herbrand theorem (p. 40): a normal classical deduction of an ∃ or ¬¬∃ formula from ∀ and ¬∃ formulas
can be rebuilt as a quantifier-free normal deduction of a finite disjunction of instances from instances, and "in both
directions the new deduction will contain only those terms which were occurring in the initial one."

### FEAS (§4, pp. 42–45)

> The theory's non-logical symbols are 0, 1, +, ⌊log₂ …⌋ and ≤. Let FEAS₀ denote a collection of closed universal
> formulas (with terms of intuitively feasible length) which are feasibly true in an intuitive sense, such as
> ∀x(x ≠ x + 1 ≠ 0), ∀x∀y ≠ 0(x ≤ log₂ y ⇒ x + 1 ≤ log₂(y + y)), log₂ 1 = 0 and, for definiteness, log₂ 0 = 0 … Now
> define FEAS to be FEAS₀ extended with the Main Axiom ∀y(log₂ log₂ y < 10); that is, 2^(2^10) = 2^1024 = ∞ (p. 42)

> Fact 1. FEAS ⊬ⁿ_f ⊥.
> Metatheorem for FEAS. Every normal proof of ⊥ in FEAS contains a term with ≥ 2^1024 symbols. [The relation sign is "≥" in the author version and prints as ">" in the
> OCR of the published scan.]
> Proof. By Herbrand's Theorem … each universal axiom of FEAS that occurs in a normal proof of ⊥ can be replaced by
> closed instances thereof. The value of each closed term in the language of FEAS is bounded by its size. Substitution
> instances of axioms, including the Main Axiom, would be true in the standard sense if all substituted terms were of
> length < 2^1024. Therefore, true (in the standard sense) axioms would imply ⊥, which is impossible. (p. 42)

> Fact 2. The theory FEAS is a conservative extension of FEAS₀ with respect to closed quantifier-free and (¬¬)∃-formulas.
> Fact 3. FEAS + ∀x(f(x) = x + x) ⊢ⁿ_f ⊥, where f is a new function symbol for multiplication by two. … term size of
> the proof in Fact 3 is ≈ 1000 symbols. The details are left to the reader. (pp. 42–43)

Defined predicates: M(x) := ∃y ≠ 0 (x ≤ log₂ y) ("middle"), S(x) := ∃y (x ≤ log₂ log₂ y) ("small").

> Fact 4. FEAS ⊢ⁿ_f S(0), ¬S(10), ∃x(S(x) & ¬S(x + 1)), M(0), ¬M(1024), ∀x(M(x) ⇒ M(x + 1)), ∀x ≤ y(S(y) ⇒ S(x)),
> ∀x ≤ y(M(y) ⇒ M(x)) and ∀x(S(x) ⇒ M(x)). (p. 43)
> Fact 5. FEAS ⊢ⁿ_f ¬∀x(M(x) ⇒ M(x + 1)). (p. 44)

The proof of Fact 5 is the 1024-fold modus ponens chain from the *hypothesis* ∀x(M(x) ⇒ M(x+1)); it is normal because
the implications are instances of an assumption, not conclusions of ⇒I. So A and ¬A are both ⊢ⁿ_f-provable for
A := ∀x(M(x) ⇒ M(x+1)), and ⊥ is not. "The rule A, ¬A / ⊥ is not always admissible." He redefines contradictory as
trivial: all formulas of feasible term size provable (p. 45).

### §5 A more liberal calculus (pp. 45–47)

NK′: quantifiers split into weak ∀′, ∃′ (introduced by I-rules, never eliminated) and strong ∀, ∃ (eliminated, never
the conclusion of an I-rule); classical ⊥ rule not applicable to strong-quantified conclusions. NK⁰ is NK′ with primes
erased. Claim (1): Γ ⊢⁰_f A iff Γ ⊢ⁿ_f A, because all non-quantifier detours can be normalised without creating terms.
One direction is argued; for the other "we postpone the corresponding detailed considerations to some other paper."

### §6 (pp. 47–49)

POL: polynomial numbers P ⊇ F closed under ·, axiom ∀y ∈ P (log₂ log₂ log₂ y < 10), language with x·y but no symbol
for squaring ("Otherwise, we could feasibly denote the (imaginary) number 2^(2^1024) as (…((2²)²)²…)²"). A weakening
of normality: cut formulas may contain only bounded quantifiers, and bounded induction may be added. Last remark:
"Gödel's argument on non-provability in arithmetic of its consistency does not work for formalisms (like FEAS) without
modus ponens rule."

## What is unclear or disputed

1. **It is not a count of steps.** The README of this repository and most citations say Sazonov gives "an explicit
   count of how long a contradiction must be". The Metatheorem bounds the size of the largest *term* in a *normal*
   proof; "No restriction is imposed on the number of term occurrences and on the length of proofs". With cut there is
   no lower bound claimed at all, and Fact 3 and the E_1000 theorem are his own examples of short non-normal proofs.
2. **2^1000 or 2^1024.** Abstract and introduction say 2^1000 ∉ F; the theory has no F and the axiom is
   log₂ log₂ y < 10, bound 2^1024. F appears only in §6, defined inside POL.
3. **FEAS₀ is not a fixed list.** "We will assume that this collection contains the feasibly true universal formulas
   that we need." The Metatheorem's proof needs only that each axiom is a true universal sentence and that
   val(t) ≤ |t| for closed terms; any true universal sentences in that language will do. But a checker needs a list,
   and Fact 4 needs specific ones (the log₂ doubling axiom, monotonicity, 0 ≤ x).
4. **"Normal" for classical NK with ⊥_c** is taken from Prawitz and Troelstra–van Dalen; footnote 11 admits the
   ⊥_c-conversions for NK′ are "to be defined appropriately". The Herbrand form on p. 40 is stated without proof.
5. **Is the bound tight?** A normal refutation exists classically (normalise any refutation). The shortest normal
   refutation, its term size and its length are not computed. Val(t) ≤ |t| gives term size ≥ 2^1024 exactly when a
   numeral-like term of that value is needed; whether the term must have value exactly ≥ 2^1024 or ≥ 2^(2^10) − 1 is a
   one-line check nobody wrote down.
6. **Fact 3 "left to the reader".** The intended derivation is f applied 1024 times to 1; that term has about 3·1024
   symbols under a count that includes parentheses and about 1024 without them, consistent with his "≈ 1000"; the
   derivation must still be shown normal, which needs the ≤/log₂ axioms to chain without a cut.
7. **Relation to ⊢ with both A and ¬A.** Neither Dummett's nor Magidor's objections (see `40-`, `42-`) are addressed;
   they predate or postdate without citing. The FOM exchanges (see `MAP.md`) are where this was argued.

## What a kernel that counts should take from it

- Judgement: `Γ ⊢ⁿ[s] A`, "there is a normal derivation with every term occurrence of size ≤ s". The data structure is a
  Prawitz-normal natural deduction tree; the checker verifies normality (no I-rule conclusion as major premise of the
  matching E-rule, plus the permutation conditions for ∨E/∃E) and takes the max over term occurrences. Cost: linear in
  the derivation.
- The object to test it on is completely explicit: FEAS with a pinned-down FEAS₀, Fact 4's nine theorems as derivations,
  Fact 5's 1024-step chain (a derivation with about 2·1024 nodes, term size about 2·1024), and the meta-statement
  "no accepted derivation of ⊥ has s < 2^1024".
- The Metatheorem is provable inside an ordinary proof assistant as a theorem about the checker: for every normal
  derivation d of ⊥ from FEAS, termsize(d) ≥ 2^1024. Its proof is Herbrand for normal derivations plus val(t) ≤ |t|.
  That would be the first mechanised theorem of this subject.
- A design warning: closure under modus ponens fails by design (Facts 4 and 5). Any kernel in which `A` and `A → B`
  give `B` at unit cost with unbounded cut formulas proves 2_{1000} "exists" in a page.
