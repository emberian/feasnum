# The alternative set theory (AST): axioms, FN, and metamathematics, from Sochor I–III and Pudlák–Sochor

## 0. What was read

- A. Sochor, "Metamathematics of the alternative set theory. I", *Comment. Math. Univ. Carolinae* 20(4), 1979,
  pp. 697–722 (dml.cz 105962). Typescript scan with OCR layer. Read in full; the axioms and definitions
  (pp. 702–705) and the theorem `N^FV = FN` (p. 715) checked against the page images. Cited as **S I**.
- A. Sochor, "… II", *CMUC* 23(1), 1982, pp. 55–79 (dml.cz 106132). Read in the OCR text, which is poor: §4, §5,
  the end of §6 and §7 were readable; the tree construction of §6 (pp. 70–72) was only skimmed. Cited as **S II**.
- A. Sochor, "… III", *CMUC* 24(1), 1983, pp. 137–154 (dml.cz 106212). Read in full; pp. 145–147 checked against the
  page images. Cited as **S III**.
- P. Pudlák and A. Sochor, "Models of the alternative set theory", *J. Symbolic Logic* 49(2), 1984, pp. 570–585,
  doi:10.2307/2274190. Read in full from the text layer. Cited as **P–S**.
- Archive copies: `sochor1979-…-1`, `sochor1982-…-2`, `sochor1983-…-3`,
  `pudlak-sochor1984-models-of-the-alternative-set-theory` (`.pdf` and `.txt` each).
- **Not obtained:** P. Vopěnka, *Mathematics in the Alternative Set Theory*, Teubner 1979. A copy is catalogued
  (Teubner-Texte zur Mathematik, 120 pp.) but the file server returned gateway timeouts on every attempt across
  four mirrors; the member download route refused the key; Internet Archive has no copy. The Russian translation
  (Mir 1983) is catalogued and was not fetched. Everything below attributed to the book ("[V]") is as reported by
  Sochor, by Pudlák–Sochor, or by Haniková 2026 (who cites pages), and is marked so. Sochor's stated aim is to
  give the same theory minimally: "all axioms of [V] are provable in our formal theory and conversely" (S I p. 710).

---

## 1. Language and basic definitions (S I pp. 701–703)

One sort of variables, capital letters, for **classes**; two binary predicates `∈`, `=`. Classical first-order
logic.

- `Set(X) ≡ (∃Y) X ∈ Y`. Lower-case variables range over sets.
- *Normal* formulas quantify only set variables; *set-formulas* are normal formulas with only set variables and
  constants.
- Semiset: "A class is called semiset iff it is a subclass of a set, i.e. `Sms(X) ≡ (∃y) X ⊆ y`." A *proper*
  semiset is one that is not a set.
- Finite: "A class is finite iff each its subclass is a finite set from Cantor's point of view, i.e.
  `Fin(X) ≡ ((∀Y ⊆ X) Set(Y) & (∀Z ⊆ P(X))(0 ≠ Z → (∃z ∈ Z)(∀y)(y ⊂ z → y ∉ Z)))`." P–S (p. 572) use the
  shorter form "in AST we use the adjective 'finite' for sets having no proper subclasses"; the two agree under
  induction (S I p. 706).
- `We(A, R)`: `R` linearly orders `A` and every non-empty **subclass** of `A` has an `R`-first element.
- Countable: `Count(X) ≡ ¬Fin(X) & (∃R)(We(X, R) & (∀x) Fin(R″{x}))`: infinite with a well-ordering all of whose
  segments are finite. Uncountable: neither finite nor countable.
- `X ≈ Y`: there is a one-one mapping (possibly a proper class) of one onto the other.

## 2. The axioms

### 2.1 Sochor's system A1–A8 (S I pp. 702–705)

- **A1 Extensionality for classes.** `(∀X, Y)((∀Z)(Z ∈ X ≡ Z ∈ Y) ≡ X = Y)`.
- **A2 Schema of existence of classes** (Morse-style, impredicative). For **every** formula `Φ`:
  `(∀X_1 … X_k)(∃Y)(∀x)(x ∈ Y ≡ Φ(x, X_1, …, X_k))`.
- **A3 Existence of sets.** `Set(0) & (∀x, y) Set(x ∪ {y})`.
  A1–A3 is the "theory of classes" `TC`.
- **A4 Axiom of GB-class.** There is a code `S` of a family of classes satisfying the Gödel–Bernays group-B axioms
  none of whose members other than `V` is *nearly universal* (`Nun(X) ≡ 0 ∈ X & (∀x ∈ X)(∀y)(x ∪ {y} ∈ X)`).
  Equivalent (S I p. 704, proved S II §4) to induction for all formal set-formulas with Gödel number in FN:
  `(∀φ ∈ FSL) V ⊨ [(φ(0) & (∀x, y)(φ(x) → φ(x ∪ {y}))) → (∀x) φ(x)]`. This is strictly stronger than the schema
  **A41** of induction for metamathematical set-formulas, which is what [V] has; "the direct formalization of
  Vopěnka's axiom of induction is too weak" (S I p. 698). P–S (p. 572): "A reason for accepting A4 instead of the
  usual scheme is to make FN as close to metamathematical natural numbers as possible."
- **A5 Prolongation axiom.** "Every countable function is a subclass of a function which is a set, i.e.
  `(∀F)(Count(F) → (∃f) F ⊆ f)`."
- **A6 Axiom of choice.** `(∃R) We(V, R)`: the universal class can be well-ordered.
- **A7 Axiom of cardinalities.** `(∀X, Y)((Uncount(X) & Uncount(Y)) → X ≈ Y)`: exactly two infinite cardinalities.
- **A8 Schema of regularity** for set-formulas: `(∃x)Φ(x) → (∃x)(Φ(x) & (∀y ∈ x)¬Φ(y))`.

P–S (p. 571–572) present the same theory as seven axioms, merging induction and regularity into
`(∀φ ∈ FSL) V ⊨ [(φ(0) & (∀x, y)[(φ(x) & φ(y)) → φ(x ∪ {y})]) → (∀x)φ(x)]`.

### 2.2 Weakened forms, and what [V] itself postulates (S I §2, pp. 705–710)

- A11 extensionality for sets; A21 class existence for normal formulas; A22 the class of all finite sets exists;
  A41 induction schema for set-formulas.
- **A51** "There is a countable class `X` so that every subclass of `X` can be obtained as an intersection of `X`
  with a set". **A52** "Axiom of existence of proper semisets: `(∃X)(Sms(X) & ¬Set(X))`", which "was already
  postulated in [V] as an axiom". `A5 → A51 → A52` in `TC + A41`.
- A61 countable choices of sets; A71 "Every two infinite sets are equivalent".
- **Extensional coding.** [V] has an axiom of extensional coding in place of A6: "The axiom of choice is implied by
  the axiom of extensional coding (see §§5, 6 ch. I [V]); on the other hand the axiom of extensional coding is a
  trivial consequence of the axiom of choice" (S I p. 710). The derivation of A6 from extensional coding in [V]
  uses the axiom of cardinalities essentially (S III p. 152). In Sochor's system, families of classes are coded
  by a single class `S` through `η`-elements `X = (S″{1})″{x}` (S I p. 703), and "in the whole of [V] we can
  restrict ourselves to 'codable classes'" (p. 711). Sochor's system does not keep [V]'s sets of proper classes.
- So [V]'s list, as reported: extensionality for sets, existence of sets, induction schema, regularity, existence
  of classes, sets as particular classes, existence of proper semisets, prolongation, extensional coding, two
  cardinalities.

### 2.3 Which axioms are about sets alone

"`ZF_Fin` is equivalent to the theory with the axioms A11, A3, A41 and A8" (S II p. 59–60), where `ZF_Fin` is ZF
with infinity replaced by its negation. All sets are finite in Cantor's sense. `AST` without A5 plus `¬A52` is
equivalent to `KM_Fin` (S II p. 60): without proper semisets AST is just Kelley–Morse over hereditarily finite
sets. The specifically alternative content is prolongation.

---

## 3. N and FN

### 3.1 Definitions

- `N`: the class of natural numbers, defined by a set-formula as usual (von Neumann ordinals of the finite-set
  universe; S I p. 715 gives the formula). `(N, +, ·)` is a model of PA inside AST.
- "The class FN of all finite natural numbers is defined by `FN = {x ∈ N; Fin(x)}`" (S I p. 707); equivalently
  `FN = {α ∈ N; (∀Z ⊆ α) Set(Z)}` (P–S p. 572). A number is finite when it has no proper subsemiset.
- `FV`, the finite universe: sets lying in the domain of a finite `∈`-respecting well-ordering (S I p. 713); "the
  minimal class containing 0 and saturated w.r.t. those set-successors which are its subclasses".

### 3.2 What is proved about FN

1. **FN is the N of an inner model of finite set theory.** `FV` with `∈` is an interpretation of `KM_Fin` in `TC`
   (S I p. 714), and "Theorem (TC + A41). `N^FV = FN`" (p. 715). So `(FN, +, ·)` satisfies PA, and with its
   subclasses it satisfies full second-order comprehension and induction. P–S p. 572: "in the alternative set
   theory both N and FN are models of Peano arithmetic."
2. **Closure.** From 1, FN contains 0 and is closed under successor, `+`, `·`, and exponentiation, and under every
   function PA proves total: for set-formulas built from restricted formulas and the operations `P`, `⋃`,
   `Φ^FV(x) ≡ Φ(x)` for `x ∈ FV` (S I p. 715), so the functions of `N` restricted to FN are the functions of the
   inner model. Haniková 2026 (p. 9) cites [V] p. 62 for closure under exponentiation directly. More is true:
   the consequences of AST in the language of `ZF_Fin` plus a predicate for FN include "`A_3* ↾ L(A_2)` for FN with
   `+`, `·` and its subclasses" (P–S Cor. 4.7), i.e. FN with its subclasses satisfies every second-order
   consequence of third-order arithmetic with choice and CH. FN is closed under every function provably total in
   third-order arithmetic.
3. **FN is countable; N is not.** "The class FN is infinite and therefore it is countable. (Let us note that in AST
   the class N itself is uncountable.)" (S I p. 707).
4. **FN is a proper semiset exactly because of prolongation.** In `TC + A41` alone the proof of `N^FV = FN` shows
   only: if some `α ∉ FV` exists then `FV ∩ N ⊆ α` and `FV ∩ N` is not a set (p. 715). The existence of
   `α ∈ N − FN` is A52, which follows from A5. In `AST − A5 + ¬A52 = KM_Fin` there are no proper semisets and
   `FN = N`.
5. **Induction.** Every non-empty subclass of FN has a least element ("in AST every `X ⊆ FN` has the first
   element", S III p. 150): full class induction on FN. On N induction holds only for set-formulas (A4/A41);
   "there are subclasses of N having no first element in the natural ordering (the class `N − FN` can serve as an
   example)" (P–S p. 572). FN itself is the standard counterexample to class induction on N: it contains 0, is
   closed under successor, and is not N.
6. **No sharp upper edge.** "by the prolongation axiom there is no countable sequence cofinal with FN from above"
   (P–S p. 577): `N − FN` has no least element and no countable coinitial sequence. Every countable function on FN
   extends to a set function defined on some `α ∈ N − FN` (A5).
7. **FN is the least cut.** "Every model of AST determines a nonstandard model of PA and a set of cuts in it. There
   is the smallest cut among them, which is the class FN" (P–S p. 571); "FN is the smallest cut definable" in the
   model (p. 575).
8. **Two metamathematics.** Formulas and proofs coded in FN are "finite formulas", "finite proofs"; `Con_F` is
   consistency with respect to proofs in FN, `Con` with respect to proofs in N (S I §3). "the length of any finite
   proof is a finite natural number" (p. 717). AST proves `Con_F(ZF_Fin)` and does not prove `Con(ZF_Fin)`
   (S III pp. 146–147). Inner consistency (P–S §3, Thm 3.2): for each formula `Φ` of `ZF_Fin`, AST proves
   `(∀a)[(a ∈ FN & Φ(a)) → Con_FN(ZF_F + Φ(a))]`: no proof of FN length refutes a true fact about a finite number.

### 3.3 What AST says about a specific number such as `2^1024`

- For every metamathematical numeral `n̄`, AST proves `n̄ ∈ FN` (0 and successor, by 3.2(2)); for a closed term
  such as `2^1024` the proof is short, by closure under exponentiation. So **AST proves `2^1024 ∈ FN`.**
- **Theorem (S III p. 146).** "Let `Φ(z)` be a set-formula. If AST ⊢ `(∃n ∈ FN) Φ(n)` then there is `m ∈ ω` such
  that `ZF_Fin ⊢ (∃n < m̄) Φ(n)`." Proof: otherwise `ZF_Fin ∪ {¬Φ(m̄); m ∈ ω}` is consistent and has an ultrapower
  expansion to a model of AST with `FN = ω` (first theorem of §9). Sochor: "in some sense members of FN give a true
  picture of ω … we are able to describe precisely enough only those elements of FN which correspond to elements
  of ω".
- The same theorem fails with N in place of FN (Remark, p. 147, Hájek's example with a least inconsistency proof).
- AST does not decide whether FN is standard. There are models with `FN = ω` (ultrapowers) and models with FN
  nonstandard, e.g. models of `AST + ¬Con_F(AST)` (S III p. 146). "For any nonstandard natural number `a`" of a
  resplendent model of `ZF_Fin` there is an expansion to AST with `FN ⊆ a` (P–S Thm 2.6): FN can be placed below
  any given nonstandard number, never below a standard one.
- [V] also sketches "witnessed universes", in which a proper semiset is postulated inside a concrete set; as
  quoted by Haniková 2026 (p. 9): "The theory of witnessed universes is in fact inconsistent in the classical
  sense." The formal AST of Sochor has no such axiom, and by the theorem above `AST + (c ∉ FN)` is inconsistent
  for every closed term `c`.

---

## 4. Consistency, interpretability, conservativity

All results are relative; the metatheory for the model constructions is ZF, and "can be proved in theories much
weaker than ZF (e.g. `KM⁻` + 'HC is a set' is strong enough)" (S III p. 148).

1. **Models.** Take a countable model of `ZF_Fin` (e.g. the hereditarily finite sets), a nontrivial ultrapower
   over ω, and add **all** subsets of the ultrapower as classes; under CH this is a model of AST (S III p. 145;
   P–S pp. 572–573). "The prolongation axiom A5 follows from saturatedness"; CH is needed for A7 and is removed by
   passing to an inner model. For every consistent `T ⊇ ZF_Fin` there is a model of AST whose sets satisfy `T` and
   whose FN is ω (S III p. 145).
2. **Conservativity.** "AST is a conservative extension of `ZF_Fin`, i.e. for every set-formula `Φ` we have
   AST ⊢ Φ iff `ZF_Fin` ⊢ Φ" (S III p. 145). Proved model-theoretically from 1, in ZF. About sets alone AST knows
   exactly what PA knows.
3. **Interpretability strength.** "AST is mutually interpretable with `A_3`" (third-order arithmetic) and with
   `KM⁻` (Kelley–Morse without power set) (S II pp. 72–75). AST is interpretable in `TC + A51 + A61`. `KM_Fin`
   (≈ second-order arithmetic) and `AST − A5 + A52` are strictly weaker: there is no interpretation of AST in them
   (S II §7). So conservativity over PA for set-sentences coexists with third-order-arithmetic strength for
   interpretability; the gap is carried by classes and by `Con_F` versus `Con`.
4. **Non-finite-axiomatizability and independence.** AST is not finitely axiomatizable; each of A4, A5, A7, A8 is
   independent of the rest (S III §8); independence of A6 is Vencovská's.
5. **Set reducts (P–S).** The set universe of any model of AST is a recursively saturated model of `ZF_Fin`
   (Thm 2.1); a countable model of `ZF_Fin` expands to a model of AST iff it is recursively saturated (Cor. 2.8).
   For countable recursively saturated `M` and `a < b` in `N^M`, there is an expansion with `a ∈ FN`, `b ∉ FN` iff
   there is a cut `J` with `a ∈ J`, `b ∉ J`, `(J, +, ·) ⊨ A_3* ↾ L(PA)` and `(M, J) ⊨ IC` (Cor. 4.9): the cut must
   satisfy the first-order theory of third-order arithmetic, and "must be shorter than the length of certain proofs
   of inconsistency".
6. **Axiomatization of the FN-fragment (P–S Cor. 4.7).** The consequences of AST in the language of `ZF_Fin` plus a
   predicate FN are axiomatized by `ZF_F`; `A_3* ↾ L(A_2)` for FN and its subclasses; IC for FN.

---

## 5. Questions the calculus must answer (with the source's own answer)

1. **Is the feasible part closed under successor?** Yes, outright, with no index or grade: FN is a cut closed
   under successor, `+`, `·`, exponentiation and every function provably total in third-order arithmetic
   (§3.2(1,2)). There is no notion of "one more step costs something".
2. **Does the feasible part have a last element?** No. FN has no last element; `N − FN` has no first element and no
   countable coinitial sequence (§3.2(5,6)). Each `α ∈ N − FN` is a set with a last element in its set-ordering,
   and FN is a proper initial part of it.
3. **How is the paradox of induction avoided?** By restricting induction on N to set-formulas. FN is a class, not a
   set, so "0 ∈ FN and FN closed under successor" does not yield `FN = N`. Inside FN induction is unrestricted
   (§3.2(5)).
4. **Is there one number series or two?** One series N, with FN a definable subclass of it. FN is not a separate
   sort; every finite number is literally a natural number, and the operations on FN are the restrictions of those
   on N. There is no map between series and no identification process.
5. **Is any specific numeral infeasible?** No, and none can be: AST proves every closed term is in FN, and
   `AST + (c ∉ FN)` is inconsistent for closed `c` (§3.3). What exists beyond FN is unnamed: AST proves
   `(∃α ∈ N) α ∉ FN`, no closed term denotes such an `α`, and there is no least one.
6. **Are quantifiers bounded by domains, and what moves a statement between domains?** Quantifiers are ordinary;
   there are set quantifiers and class quantifiers and no graded bounds. The transfer device between the finite and
   the whole is **prolongation** (A5): a countable function, in particular one defined on FN, extends to a set
   function defined beyond FN. In model-theoretic terms this is saturation/overspill (P–S p. 575 uses overspill
   "because FN is the smallest cut definable … and it is nonstandard"). Transfer of set-formulas between `FV` and
   `V` holds only under the optional axiom A9 "FV is elementarily equivalent to V", which is undecidable in AST
   (S III pp. 143–144).
7. **What is the relation between the length of a proof and feasibility?** AST distinguishes proofs of FN length
   from proofs of N length (§3.2(8)): it proves consistency of its own set theory for FN-length proofs and cannot
   prove it for N-length proofs; inner consistency says facts about finite numbers survive all FN-length proofs.
8. **Is there a consistency proof, and where?** Relative consistency by ultrapower in ZF (or `KM⁻` + "HC is a
   set"); conservativity over `ZF_Fin` for set-formulas; mutual interpretability with third-order arithmetic (§4).
   No finitistic or PA-level consistency proof is claimed, and none is possible for the whole theory since AST
   interprets third-order arithmetic.
9. **Is logic classical, are terms total?** Classical first-order logic, total operations, no existence predicate.
10. **Is "finite" a size or a kind?** A kind: "finite" means every subclass is a set (no vagueness inside), not
    smallness. A set is infinite when it contains a proper semiset. This is the notion that AST offers in place of
    a bound.

---

## 6. Corrections to `50-hanikova-2026-eberl-mycielski.md` and `MAP.md`

Against note 50, §1 (the summary of Haniková; checked here against Sochor and Pudlák–Sochor, not against [V]):

1. Item 1, "the class layer adds comprehension for non-normal formulas, the prolongation axiom …, and a class
   well-ordering axiom": the list omits the axiom of cardinalities A7 (S I p. 704; P–S p. 572) and the
   strengthened induction A4. With these the description matches.
2. Item 1, "Sochor (1983) proved AST is conservative over `ZF_fin`": correct, for set-formulas (S III p. 145). It
   should be read together with S II p. 75: AST is mutually interpretable with third-order arithmetic, so it is not
   a weak theory.
3. Item 2, "inside a formally finite nonstandard `α ∈ N \ FN`": "nonstandard" is a statement about models, not a
   theorem. AST proves `N − FN ≠ ∅`; FN itself may be nonstandard in a model (S III p. 146; P–S Thm 2.2).
4. Item 3, closure of FN under exponentiation: confirmed independently of [V] p. 62 by `N^FV = FN` (S I p. 715),
   and it understates the closure: FN satisfies PA and, with its subclasses, the second-order consequences of
   third-order arithmetic (P–S Cor. 4.7).
5. Item 3, witnessed universes "classically inconsistent for the exact Parikh/Solovay reason": the papers read
   here give the reason directly: AST proves `c ∈ FN` for every closed term `c` (§3.3), so adding `c ∉ FN` is
   inconsistent outright. The sources read do not mention Parikh or Solovay.
6. The quotation and page numbers from [V] in note 50 (pp. 62, 9) remain unverified against the book, which was
   not obtained.

Against `MAP.md` §1.6:

7. "P. Vopěnka, Mathematics in the Alternative Set Theory … [MEMORY]. Semisets and the horizon." stays [MEMORY]
   for the book. Sochor I–III and Pudlák–Sochor 1984 are [READ] and should be listed as the formal sources:
   they supply the axioms (S I), the interpretability results (S II), conservativity and the theorem on FN
   witnesses (S III), and the characterization of FN cuts (P–S).
8. "Sazonov calls F a 'semi-set' after it": in AST a semiset is any subclass of a set (S I p. 703); the relevant
   notion for a feasible initial segment is a *proper* semiset that is a cut, and AST's FN is such a cut closed
   under exponentiation (§3.2), which a segment excluding some `2^k` with `k` inside it is not. The label transfers
   the word, not the closure properties.
