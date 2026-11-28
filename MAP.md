# MAP

Who has worked on feasible numbers and proof length since Esenin-Volpin, where people argued about it, and what is
still undone. Compiled 2026-11-27 from the archived FOM list, the StackExchange API, Wayback captures, author pages
and the papers themselves.

Markers. [READ]: the text or post was read. [ABSTRACT]: abstract or search snippet only. [MEMORY]: background
knowledge, nothing fetched; a DOI on such an item was returned by Crossref for the citation and checks the
bibliography, not the content. Quotes are verbatim. Works that have a note in `sources/` get one line and the file
name; read the note for the content.

FOM links. `https://cs.nyu.edu/pipermail/fom/` returned 404 on 2026-11-27. The paths below are the canonical ones;
prefix them with `http://web.archive.org/web/2024/` if they are still dead. The texts were read from an archive copy
of the list (23,813 messages, 1997-09 to 2023-03).

## 0. What the literature says about the README's central sentence

The README says the theory "F(0), F closed under successor, not F(2^1000)" is inconsistent "only by a derivation with
more than 2^1000 steps". That holds for cut-free or normal derivations and for bounds on term size. It fails for
ordinary first-order logic with cut. The printed bounds:

| Proof notion | Measure | Cost of refuting F(0), F(x)→F(Sx), ¬F(m) | Source |
|---|---|---|---|
| Fitch natural deduction, no arithmetic, numeral as S..S0 | steps | at most 6·⌈log2 m⌉ + 6 | Dean 2018 fn. 29, after Boolos 1991 |
| T ⊇ Q, binary numeral, cut | symbols | O((log m)^2) | Pudlák 1998, Lemma 6.3.3 |
| Q(exp), m a closed term t in +, ×, exp, cut | lines | O(\|t\|) lines, each of size O(\|t\|) | Jeřábek, MathOverflow 365555 |
| F also closed under +, ·; exp terms; m a tower of height n | lines | O(n) (Solovay) | Carbone–Semmes 1996 §9 |
| language with faster functions (Ackermann) | deduction length | polynomial in log* m, above and below | Pakhomov, MathOverflow 365607 |
| tree-form Hilbert proofs with ε-style quantifier axioms | n, k, r (see 1.2) | none while m > n·e*(r, k(k+1)/2) | Parikh 1971 Thm 2.2a |
| normal natural deduction in FEAS | largest term | a term of ≥ 2^1024 symbols must occur | Sazonov 1995 Metatheorem |
| cut-free sequent proofs of I(tower of height n) | lines | at least tower-of-height-n many | Pudlák 1998 Thm 5.2.3 |

This repository's `artifact/feas.py` checks an explicit 124-line refutation for m = 2^1024 with successor closure
only, and a tower of height h in 57h − 26 lines. No explicit derivation of this kind was found in print or in any
forum (section 3).

Three choices each move the bound by an exponential or a tower: whether cut is free, whether a step is a line, a
symbol or the largest term, and which terms the language can write.

## 1. Who has worked on this since

### 1.1 Esenin-Volpin's own texts and their reviews

- 1959 «Анализ потенциальной осуществимости»: `sources/01-esenin-volpin-1959.md`.
- 1960 «К обоснованию теории множеств»: `sources/02-esenin-volpin-1960.md`.
- 1961 Warsaw paper, with the ZF sketch: `sources/03-esenine-volpine-1961.md`.
- 1964 congress talk: `sources/04-esenin-volpin-1964.md`.
- 1970 Buffalo paper: `sources/05-yessenin-volpin-1970.md`.
- 1981 LNM 873 paper: `sources/06-yessenin-volpin-1981.md`.
- 1995 Obninsk «Формулы или формулоиды?»: `sources/07-esenin-volpin-1995-obninsk.md`.
- Reviews by Curry, Heyting, Kreisel, Kreisel–Ehrenfeucht, Schein, Geiser: `sources/08-reviews-1962-1975.md`.
- Neretin's account: `sources/09-neretin-2013.md`.

Items not in `sources/`:

- Yu. A. Neretin, «Материалы о научной деятельности Есенина-Вольпина», scan archive.
  https://www.mat.univie.ac.at/~neretin/esenin/volpin1.html [READ]. Neretin's classification: «Основная работа. Она
  одна (это вовсе не цепочка последовательных работ). Существует в 5 версиях» (1959, 1960, 1961, 1970, 1981). The
  page links scans of all five and of the MathSciNet reviews. The second article in «Проблемы Гильберта» (1969,
  pp. 83-91, https://math.ru/lib/377) is, per Neretin, the same work again.
- R. Parikh, MR0432418, review of Geiser 1974. https://www.mat.univie.ac.at/~neretin/esenin/parikh.html [READ].
  "There is no discussion, as there ought to be, of how the proposed consistency proof meets the conditions imposed
  by Gödel's second theorem. [...] Surely, fifteen years after the initial announcements and claims, the mathematical
  community deserves something a bit more solid." Left open: the "fuller version" Geiser promised did not appear.
- C. F. Kielkopf, MR644507, review of the 1981 paper. https://www.mat.univie.ac.at/~neretin/esenin/LN.pdf [READ].
  Calls it "This very demanding sketch" and sends the reader to Isles's paper in the same volume.
- A. S. Yessenin-Volpin and C. Hennix, "Beware of the Gödel–Wette paradox", arXiv:math/0110094 (2001).
  https://arxiv.org/abs/math/0110094 [ABSTRACT]. Claims "a counterexample to the impossibility, by Gödel's second
  incompleteness theorem, of proving a formula expressing the consistency of arithmetic in a fragment of arithmetic",
  and says of Wette "we have failed to understand the details of [Wette's] work". It promises "a single monograph".
  It is the only late text of his on arXiv. A MathOverflow question asking whether anyone had read it got no answer
  (2.2, M9).
- R. Lisker, "Alexander Esenin-Volpin, Russian mathematician-dissident", Ferment VIII #2-#6 (1993-94).
  https://www.fermentmagazine.org/FermentVIII/Volpin1.pdf [READ]. No mathematics. It records that Jim Geiser "was
  organizing a project to translate his research in mathematical logic into English", and that Christer Hennix held
  "a 700-page document, a compilation of materials about Intuitionism".

### 1.2 Feasibility predicates and almost-consistent theories

- Parikh 1971: `sources/10-parikh-1971.md`. Theorem 2.2a bounds n·e*(r, k(k+1)/2), where n counts uses of
  F(x)→F(Sx), k counts quantifier axioms on F-formulas and r is their quantifier count, in tree-form proofs. It does
  not bound total length. The open question at the end of his §1: "nonstandard formal theories are conservative
  extensions of their standard parents. Is there, nonetheless, a decrease in length of proofs?" [READ, OCR text]
- Sazonov 1995: `sources/11-sazonov-1995.md`. The Metatheorem bounds the largest term in a normal proof of ⊥ in
  FEAS; it puts no bound on length.
- Gandy 1982: `sources/20-gandy-1982.md`. Isles 1981: `sources/21-isles-1981.md`. Geiser 1974:
  `sources/22-geiser-1974.md`. Dragalin 1985: `sources/23-dragalin-1985.md`. Orevkov 1990:
  `sources/24-orevkov-1990.md`. Isles 1992: `sources/25-isles-1992.md`. Carbone 2000: `sources/34-carbone-2000.md`.
- Yu. V. Gavrilenko, "Monotone theories of feasible numbers", Doklady AN SSSR 276 (1984) 18-22. [MEMORY; the citation
  is from Pudlák's bibliography, no DOI or URL found.] Pudlák names it with Parikh, Dragalin and Orevkov as the prior
  work on theories with no feasible contradiction.
- S. Buss, "Bounded arithmetic, proof complexity and two papers of Parikh", APAL 96 (1999) 43-55.
  https://mathweb.ucsd.edu/~sbuss/ResearchWeb/parikh/paper.pdf [READ §§2-3]. Established: a summary of Parikh's
  theorem, "the value of θ is superexponentially larger than the size of the PA⁺_F-proof", and the follow-ups
  "Dragalin [11] and Carbone [7]". Left open there: "whether the k-step provability problem is undecidable for all
  schematic formulations of first-order logic or Peano arithmetic with a binary function symbol in the language."
- A. Carbone, same paper as `sources/34`, Remark 4.6, for the open point: "Parikh's bound depends only on the number
  of steps in proofs involving F-formulas. Dragalin's bound takes into account the number of steps formalized in
  Peano Arithmetic as well. It remains open if such a bound is in fact optimal or not." [READ]

Sazonov after 1995. His publication list, https://www.csc.liv.ac.uk/~sazonov/papers.html [READ], has no feasibility
paper after 1995. The later statements of the theory are slides and list postings:

- V. Sazonov, "On Feasible Numbers (How to Formalize?)", slides, 2007.
  http://www.csc.liv.ac.uk/~sazonov/papers/lcc-sli-07.ps [READ, first ten slides]. No new theorem. "All abbreviating
  mechanisms (defining new notions) should be included in or excluded from a formalism explicitly"; "Our (actually,
  experimental) technical considerations, though quite simple, have some unusual consequences, the role of which is
  not completely understood, yet."
- V. Sazonov, FOM, 2006-02-10, the axioms and rules in one message.
  https://cs.nyu.edu/pipermail/fom/2006-February/009746.html [READ]. Language 0, 1, +, log, <; universal axioms
  including "forall y log log y < 10"; "only normal deductions are allowed (resp., cut rule should be excluded)";
  "THE ABOVE THEORY IS FEASIBLY CONSISTENT (use Herbrand theorem to show that any proof of contradiction must contain
  a formal term of the length > 2^1000)". On 2006-02-18 (009874) he adds: "it is even feasibly consistent that
  0,1,2,... < 1000, and even 0,1,2,... < 100. (There is a subtle formal difference with (2), but let me omit
  comments.)" Left open by the 1995 paper in his words: "Actually, in this paper we only mention such-and-such
  abbreviation mechanisms without introducing them rigorously." The list of universal axioms FEAS_0 is never fixed.
  The promised paper on the split-quantifier calculus of §5 was not found.
- V. Sazonov, FOM, 2013-01-24, his last post on the subject.
  https://cs.nyu.edu/pipermail/fom/2013-January/016918.html [READ]. "Even the tower 2_{1000} (of the height 1000)
  would be too low, so that the axiom (2) all feasible numbers < 2_{1000} is actually contradictory in his approach.
  (It can be formally derived that 2_{1000} is feasible.)" And: "As I remember from a personal discussion with Parikh
  in 1995, he considers this as a "truth", but only (1) - with much higher upper bound was possible to consistently
  postulate."
- V. Sazonov, "A logical approach to the problem P=?NP", MFCS'80, LNCS 88, 562-575.
  http://www.csc.liv.ac.uk/~sazonov/papers/MFCS80.pdf [MEMORY for content]. Arithmetic on {0,…,□} with a largest
  number. On FOM (2007-10-16, 2007-October/012054.html [READ]) he says this route, with nothing postulated about □,
  "will become, in fact, a theory of polynomial time computability (routinely equivalent under appropriate
  formulation, say, to Cook's theory PV)".
- The PSSV-2018 item on his page (http://www.csc.liv.ac.uk/~sazonov/papers/PSSV-2018-Submission-12.pdf [READ]) is a
  memorial note for Trakhtenbrot, Valiev and Dekhtyar. It has no feasibility content.

Later proposals in the same family:

- M. Mannucci and R. Cherubin 2006: `sources/47-mannucci-cherubin-2006.md`. Sequel: M. Mannucci, "Model Theory of
  Ultrafinitism II: Deconstructing the Term Model (First Draft)", arXiv:2311.17931 [ABSTRACT]: Kripke-style
  semantics. Part I states Parikh's bound as a bound on proof length, which it is not.
- M. Gajda, "Consistent ultrafinitist logic", arXiv:2106.13309; TYPES 2023,
  https://doi.org/10.4230/lipics.types.2023.5 [READ abstract and §§1-2]. Every judgement carries a bound on "the
  number of steps that the proof is permitted to make (along with upper bound on the size of the output)". No
  implementation was found.
- J. D. Hamkins, "A potentialist conception of ultrafinitism", arXiv:2512.06564 (2025).
  https://arxiv.org/abs/2512.06564 [READ abstract, §7, questions]. Uses "Theorem 1 (Paris). Every model of finite
  arithmetic M ⊨ FA arises by truncating a model of bounded induction M* ⊨ IΔ0 at some number n ∈ M*, possibly
  nonstandard, and conversely." Left open in print: "(1) What are the modal validities of the potentialist system of
  all models of FA under end-extension?" and the same for IΔ0.
- P. Gorbow and Ø. Linnebo, "Feasible constructivism", arXiv:2602.06802 [ABSTRACT]. Claims "a system of strictly
  bounded arithmetic, introduced by Sam Buss, precisely formalizes the feasibilist view so as to satisfy Dummett's
  requirements".
- T. Yamada, "Wright's Strict Finitistic Logic in the Classical Metatheory: The Propositional Case",
  arXiv:2301.12070, and "Wright's First-Order Logic of Strict Finitism", arXiv:2408.06271 [ABSTRACT]. Sound and
  complete Kripke semantics and proof systems for a reconstruction of Wright's 1982 appendix. "The logic lacks the
  law of excluded middle and Modus Ponens".

### 1.3 Ultrafinitism and strict finitism (philosophy)

- Dummett 1975: `sources/40-dummett-1975.md`. Wright 1982: `sources/41-wright-1982.md`. Magidor 2007/2012:
  `sources/42-magidor-2007-2012.md`. Gaifman 2010: `sources/43-gaifman-2010.md`. Dean 2018:
  `sources/44-dean-2018.md`. Kornai 2003: `sources/45-kornai-2003.md`. Van Bendegem 2012:
  `sources/46-bendegem-2012.md`. Zeilberger 2001: `sources/48-zeilberger-2001.md`.
- W. Dean, same paper as `sources/44`, for the objection that applies to Sazonov's and Magidor's cut-free route
  [READ §3]: "even if feasibilists opt for an almost consistent theory based on a formulation of first-order logic
  without modus ponens or the cut rule, they must still presumably employ the predicate G(x) = x numbers the steps in
  a feasibly constructible derivation as part of their account of feasible reasoning. But it would appear that G(x)
  inherits whatever vagueness we take to be inherent in Yessenin-Volpin's notion of a feasible number."
- P. K. Rashevskii, «О догмате натурального ряда», УМН 28:4(172) (1973) 243-246. https://www.mathnet.ru/rus/rm4944
  [READ]. A letter to the editors, no formal system. «Вероятно, для «очень больших» чисел присчитывание единицы
  вообще не должно их менять». Left open: the theory it calls for.
- A. S. Troelstra and D. van Dalen, Constructivism in Mathematics (1988), as quoted by Sazonov [READ in Sazonov]:
  "There are considerable obstacles to overcome for a coherent and systematic development of ultra-finitism, and in
  our opinion no satisfactory development exists at present." And: "the derivations of A and A ⇒ B may still be
  within reach, but in order to apply modus ponens one might have to exceed the available natural numbers necessary
  for the length of the derivation of B."
- E. Welti, Die Philosophie des strikten Finitismus, Peter Lang, Bern 1987. [MEMORY; named by Van Bendegem on FOM as
  the historical account of Esenin-Volpin's work.]
- J. P. Van Bendegem, reading list on strict finitism. https://jeanpaulvanbendegem.be/home/papers/strict-finitism/
  [ABSTRACT, URL from a Hacker News comment].
- From memory only, no text fetched: P. Bernays, "Sur le platonisme dans les mathématiques" (1935), the source of
  Parikh's epigraph on 67^(257^729); D. van Dantzig, "Is 10^10^10 a finite number?", Dialectica 9 (1955) 272-277,
  https://doi.org/10.1111/j.1746-8361.1955.tb01332.x; G. Kreisel, review of Wittgenstein's Remarks, BJPS 9 (1958)
  135-158, https://doi.org/10.1093/bjps/ix.34.135; Hao Wang, "Eighty years of foundational studies", Dialectica 12
  (1958) 466-497, https://doi.org/10.1111/j.1746-8361.1958.tb01476.x; É. Borel on inaccessible numbers; Kolmogorov's
  small, medium and large numbers (Sazonov's reference is "Automata and life", 1979). [MEMORY]

### 1.4 Bounded arithmetic and Nelson's programme

- Nelson 1986: `sources/30-nelson-1986.md`. Buss 1986: `sources/31-buss-1986.md`.
- S. Buss, "Nelson's Work on Logic and Foundations and Other Reflections on Foundations of Mathematics" (2006).
  https://mathweb.ucsd.edu/~sbuss/ResearchWeb/nelson/paper.pdf [READ §§2-3]. Established: Theorem 1 "(Solovay [29],
  Nelson [22])": from an inductive φ, three fixed formulas give an initial segment "closed under S, + and ·".
  Nelson's "predicative" means interpretable in Q, and "the superexponential function is not predicative". Nelson's
  compatibility problem has a negative answer: "Solovay [personal communication] was able to show that the answer is
  'No.'" Buss's objection: "Since the formation of formulas such as φ2 and φ3 in Theorem 1 requires quantifying over
  all proto-integers, they implicitly assume the existence of the proto-integers as a completed infinity."
- E. Nelson, "Warning signs of a possible collapse of contemporary mathematics" (2006).
  https://web.math.princeton.edu/~nelson/papers/warn.pdf [READ end]. "For any specific numeral SSS...0 we can indeed
  prove that it is an exponentiable number, but we cannot prove that the world of exponentiable numbers is closed
  under exponentiation."
- E. Nelson, "Elements", arXiv:1510.00369, and "Inconsistency of Primitive Recursive Arithmetic", arXiv:1509.09209
  [ABSTRACT]. Posthumous, unfinished. The 2011 claim they continue was withdrawn (2.1 F5, 2.3).
- F. Ferreira and G. Ferreira, "Interpretability in Robinson's Q", Bull. Symb. Logic 19 (2013) 289-317.
  https://doi.org/10.2178/bsl.1903010 [MEMORY]. Survey of what Q interprets: IΔ0+Ω1 yes, IΔ0+exp no.
- A. Wilkie and J. Paris, "On the scheme of induction for bounded arithmetic formulas", APAL 35 (1987) 261-302.
  https://doi.org/10.1016/0168-0072(87)90066-2 [MEMORY]. IΔ0+exp does not prove Con(Q).
- A. Visser, "The predicative Frege hierarchy", APAL 160 (2009) 129-153,
  https://doi.org/10.1016/j.apal.2009.02.001; "Pairs, sets and sequences in first-order theories", Arch. Math. Logic
  47 (2008) 299-326, https://doi.org/10.1007/s00153-008-0087-1 [MEMORY].
- P. Hájek and P. Pudlák, Metamathematics of First-Order Arithmetic, Springer 1993.
  https://doi.org/10.1007/978-3-662-22156-3 [MEMORY]. Jeřábek cites "§V.5(c)" and "Thm. V.5.26" for the cut method.
- D. Taranovsky, "Arithmetic with Limited Exponentiation" (2016 preprint). [ABSTRACT, named in a MathOverflow
  answer; no URL checked.]

### 1.5 Proof length and speed-up

- Pudlák 1986: `sources/32-pudlak-1986.md`. Orevkov 1982: `sources/33-orevkov-1982.md`. Buss 1998 Handbook:
  `sources/35-buss-1998-handbook.md`. Pudlák 1998: `sources/36-pudlak-1998-lengths-of-proofs.md`.
- P. Pudlák, "The Lengths of Proofs", same chapter as `sources/36`, for the numbers used in section 0 [READ §§3.4,
  5.2-5.3, 6.2-6.3]. "6.3.3. Lemma. Suppose T ⊇ Q and ψ(x) is a formula such that T proves ψ(0) ∧ ∀x(ψ(x) →
  ψ(S(x))). Then ‖ψ(n̄)‖_T = O((log n)^2)". Thm 6.2.3: "(Friedman [1979], Pudlák [1986]) Let T be a sufficiently
  strong fragment of arithmetic axiomatized by an NP set of axioms. Then there exists ε > 0 such that for all n,
  ‖Con_T(n̄)‖_T > n^ε." Friedman's source is listed as "On the consistency, completeness, and correctness problems.
  Ohio State University, unpublished." On the theory T + I(0), I(x)→I(S(x)), ¬I(tower term): "Clearly T' is not
  consistent. We shall show, however, that there is no feasible contradiction in T'."
- R. Solovay, letter to P. Hájek, August 1976, unpublished. [MEMORY; so cited by Buss 2006.] The method of shortening
  cuts. Every upper bound in section 0 except Dean's uses it.
- A. Carbone and S. Semmes, "Making proofs without Modus Ponens", arXiv:math/9607204.
  https://arxiv.org/abs/math/9607204 [READ §9]. "We want to describe a proof of F(e2(n, 2)) with O(n) lines due to
  Solovay." Cost noted there: "the number of quantifiers in F_i(x) is 1 plus twice the number of quantifiers in
  F_{i−1}(z) and therefore grows exponentially in i". So lines are O(n) and symbols are exponential unless formulas
  are shared; Pudlák's §3.4 removes the blow-up with a polynomial-size definition.
- G. Boolos, "Zooming Down the Slippery Slope", Noûs 25 (1991) 695-706. https://doi.org/10.2307/2215638 [via Dean].
  A contradiction from F(0), successor closure, downward closure and ¬F(m) "in a number of steps proportional to
  log2(m)", with no arithmetic axioms.
- G. Boolos, "A curious inference", J. Philos. Logic 16 (1987) 1-12. https://doi.org/10.1007/bf00250612 [MEMORY].
  C. Benzmüller, D. Fuenmayor, A. Steen, G. Sutcliffe, "Who Finds the Short Proof?", arXiv:2208.06879 [ABSTRACT]:
  higher-order provers find the short proof when "only suitable shorthand notations had to be provided by hand".
- A. Freund and F. Pakhomov, "Short Proofs for Slow Consistency", NDJFL 61 (2020) 31-49.
  https://doi.org/10.1215/00294527-2019-0031 , arXiv:1712.03251 [ABSTRACT]. Restates Pudlák's conjecture that T "does
  not have polynomial proofs of the finite consistency statements Con(T + Con(T))↾n", and shows PA has polynomial
  proofs when Con is replaced by slow consistency. A. Freund, "Proof lengths for instances of the Paris–Harrington
  principle", APAL 168 (2017) 1361-1382 [MEMORY; cited by Freund on FOM].
- P. Pudlák, "Incompleteness in the finite domain", Bull. Symb. Logic 23 (2017) 405-441. arXiv:1601.01487
  [ABSTRACT]. The survey Friedman pointed Chow to (2.1 F6).
- J. Krajíček and P. Pudlák, JSL 54 (1989) 1063-1079. https://doi.org/10.2307/2274765 [MEMORY]. Short proofs of
  Con_T(n) in a weaker theory for all T exist iff an optimal propositional proof system exists.
- Classical background, from memory: Gödel 1936, "Über die Länge von Beweisen"; S. Buss, "On Gödel's theorems on
  lengths of proofs I", JSL 59 (1994) 737-756, https://doi.org/10.2307/2275906; R. Parikh, "Some results on the
  length of proofs", Trans. AMS 177 (1973) 29-36, https://doi.org/10.1090/s0002-9947-1973-0432416-x; R. Statman,
  "Lower bounds on Herbrand's theorem", Proc. AMS 75 (1979) 104-107,
  https://doi.org/10.1090/s0002-9939-1979-0529224-9. [MEMORY]

### 1.6 Other formal proposals

- Z. Haniková, "Vopěnka's Alternative Set Theory as a framework for feasible numbers", arXiv:2603.02859 (2026).
  https://arxiv.org/abs/2603.02859 [READ in full: `sources/50-hanikova-2026-eberl-mycielski.md`]. "The outcome of the particular analysis turns out to be
  negative: the Alternative Set Theory could be taken as a model of some, but not quite all features of
  Yessenin-Volpin's feasible numbers."
- P. Vopěnka, Mathematics in the Alternative Set Theory, Teubner 1979 (Russian translation, Moscow 1983). [MEMORY;
  the book was not obtained.] Semisets and the horizon. The formal sources are A. Sochor, "Metamathematics of the
  alternative set theory" I–III (Comment. Math. Univ. Carolinae 20 (1979), 23 (1982), 24 (1983)) and P. Pudlák,
  A. Sochor, "Models of the alternative set theory", JSL 49 (1984) [READ: `sources/52-vopenka-ast.md`]. Sazonov calls F
  a "semi-set" after AST; the word transfers, the closure properties do not (AST's FN is a cut closed under
  exponentiation, and AST proves every closed term is in FN).
- J. Mycielski, "Analysis without actual infinity", JSL 46 (1981) 625-633, https://doi.org/10.2307/2273760; "Locally
  finite theories", JSL 51 (1986) 59-62, https://doi.org/10.2307/2273942 [READ: `sources/51-mycielski-1981-1986.md`].
  Two different theories: 1981 has constants `ω_p` and unindexed quantifiers; 1986 relativises quantifiers to
  predicates `Ω_q`. In neither is a bound placed on proofs.
- S. Lavine, Understanding the Infinite, Harvard UP 1994. [MEMORY] Fin(ZFC), built on Mycielski's theories.
- Feng Ye, Strict Finitism and the Logic of Mathematical Applications, Springer 2011.
  https://doi.org/10.1007/978-94-007-1347-5 [MEMORY]. Analysis developed in a quantifier-free system.

### 1.7 Mechanisations and resource-bounded logics

Searched: GitHub repository search (bounded arithmetic with lean, coq, isabelle; parikh feasible; ultrafinitism;
S12), the arXiv API, a bibliographic catalogue, two web searches. Found:

- Lean 4 "Foundation", https://github.com/FormalizedFormalLogic/Foundation ; S. Saitou and M. Noguchi, "Mechanizing
  Gödel's Incompleteness Theorems and Provability Logic", arXiv:2609.13780 [READ README and §2.6.9]. Established, in
  Lean: PA⁻, IΣ_n, IΔ0+Ω1, Q; cut elimination for first-order sequent calculus; G1, G2, Löb; and a restricted
  provability predicate with a lower bound on the Gödel number of any proof of its fixpoint
  (`lower_bound_gödelNumber_proof_restrictedGödel`, with a superexponential instance), plus the Ehrenfeucht–Mycielski
  speed-up. The authors: "such discussions of restricted provability are closely related to Parikh's feasibility
  [108] and to bounded arithmetic [31]. We consider these mechanizations to be a first step in that direction." The
  measure is the Gödel number of the proof, not steps or symbols. There is no feasibility predicate and no Con_T(n)
  bound. The bound is an arithmetized predicate in the object logic plus a Lean theorem about derivations.
- https://github.com/ruplet/formalization-of-bounded-arithmetic (Lean 4, after Cook–Nguyen) [READ README]. IΔ0 and
  V0 over a modified Mathlib model theory. Early; the README says "I applied `sorry` where it was necessary for the
  library to work". The bound is in the object theory. Nothing on proof length.
- L. C. Paulson, Gödel's incompleteness theorems in Isabelle/HOL, J. Autom. Reasoning 55 (2015) 1-37.
  https://doi.org/10.1007/s10817-015-9322-8 [MEMORY]. No bound anywhere.
- E. Nelson's checker `qea`, 2011. [READ, his FOM posts] "There is no proof of correctness for qea. The full proofs
  it generates are quickly verifiable by inspection." Chow in 2014: "I don't know if Nelson ever released qea."
- Systems where a resource bound is part of a judgement, with where the bound lives. All [MEMORY] unless marked.
  - Gajda's ultrafinitist logic (1.2): object logic, steps of the proof. No implementation found.
  - calf, Niu, Sterling, Grodin, Harper, POPL 2022, https://doi.org/10.1145/3498670 [ABSTRACT]: type theory; cost is
    an effect on programs.
  - Metamath Zero, Carneiro, arXiv:1910.10703 [ABSTRACT]: engineering; the verifier runs in near-linear time in the
    proof file, and derivability itself is unbounded.
  - Bounded Linear Logic, Girard–Scedrov–Scott, TCS 97 (1992) 1-66, https://doi.org/10.1016/0304-3975(92)90386-t:
    object logic; resource polynomials in the formulas.
  - Light Linear and Light Affine Logic, Girard, Inf. Comput. 143 (1998) 175-204,
    https://doi.org/10.1006/inco.1998.2700: proof structure; a metatheorem bounds normalisation.
  - Hofmann's non-size-increasing types, Inf. Comput. 183 (2003) 57-85; Bellantoni–Cook safe recursion, Comput.
    Complexity 2 (1992) 97-110; Leivant's ramified recurrence (1995): type or syntax discipline on programs.
  - Bellantoni–Hofmann, "A new 'feasible' arithmetic", JSL 67 (2002) 104-116,
    https://doi.org/10.2178/jsl/1190150032; Cook–Urquhart IPV^ω, APAL 63 (1993) 103-200: object theory; the bound is
    on provably total functions.
  - Quantitative type theory (Atkey, LICS 2018), graded modal types (Granule, ICFP 2019), RaML, Liquid resource
    types (ICFP 2020), proof-carrying code with resource bounds (Crary–Weirich, POPL 2000): type systems for
    programs.
  - A. Critch, "Parametric bounded Löb's theorem", arXiv:1602.04184 [ABSTRACT]: arithmetized provability with a
    length parameter, on paper.
  - EVM gas, clocked semantics, Lean `maxHeartbeats`, ACL2 step limits: the bound is in an operational semantics or
    in proof search, not in the kernel's judgement.

Every mechanised system in this list bounds programs or checking time. Foundation is the only one with a
machine-checked statement about the size of derivations in a formal theory.

## 2. Where people argued

### 2.1 FOM mailing list

F1. Friedman and Sazonov on proof length, October 1998. [READ]
- Friedman, "feasibility", 1998-10-19: https://cs.nyu.edu/pipermail/fom/1998-October/002381.html . Sazonov,
  1998-10-23: https://cs.nyu.edu/pipermail/fom/1998-October/002398.html .
- Objection (Friedman): "Let 2^[n] be an exponential stack of n 2's. Obviously, we can prove in PA(F) that F(2^[n]).
  A question is: how many symbols in such a proof? The answer is: linear in n with a small constant. Also, it appears
  that you need only a tiny fragment of PA for this. [...] How explicit are the known estimates?"
- Reply (Sazonov): "Indeed, as you have actually noted yourself, there exists a feasible (without quotes!) proof in
  PA(F) of the statement F(2_1000). Note that the latter is based on a short proof in the classical predicate
  calculus (with abbreviations) of a specific formula which asserts in a sense existence of the number 2_1000." And
  on his own theory: "abbreviation of terms (unlike formulas) in a proof should be *forbidden* in the case of
  formalizing feasibility". "Alternatively, we could allow applying the cut rule, or to use any abbreviations in
  proofs, but then we are *obliged* to eliminate them (not in our imagination, but really [...])".
- The same message instantiates Parikh's theorem with θ = 2_{2^1000} and "arbitrary n, r, k < 2^995". Those numbers
  are Sazonov's, not Parikh's.

F2. Friedman asks for the file, February 2006. [READ]
- Friedman, 2006-02-08: https://cs.nyu.edu/pipermail/fom/2006-February/009716.html . Sazonov, 2006-02-10:
  https://cs.nyu.edu/pipermail/fom/2006-February/009746.html .
- Objection (Friedman): "It would seem to have to be inconsistent in the strong sense that you can easily produce an
  actual electronic file of the inconsistency."
- Reply (Sazonov): "No, this is physically impossible: the shortest contradiction proof should contain at least
  2^1000 symbols." He then lists the axioms and the rule restriction (1.2). On the derivable pair "forall x (M(x)
  implies M(x+1))" and its negation: "We could try to eliminate the cut rule from this derivation, but this is
  physically impossible - the cut elimination algorithm will never halt in our (real) world."
- No reply from Friedman to 009746 was found.

F3. Avron's program, December 2004. [READ]
- Avron, 2004-12-15: https://cs.nyu.edu/pipermail/fom/2004-December/008659.html . Sazonov, 2004-12-16:
  https://cs.nyu.edu/pipermail/fom/2004-December/008661.html ; 2004-12-28: 2004-December/008690.html .
- Objection (Avron): "Thus 2^1000 is the output of the following simple program that need only closure under
  addition: n:=0 x:=1 Until n:=1000 do x:= x+x n:=n+1 od What can the meaning of "closure under addition" possibly be
  if the above program (requiring just 2000 additions) is not executable (according to Sazonov)?"
- Reply (Sazonov): "You actually introduced the new operation f(x)=x+x, that is, abbreviation of the term x+x. [...]
  If we have only 0, 1 and +, but no abbreviating mechanism then we cannot "logically" reach 2^1000." On the constant
  (008690): "this is more or less *minimal* choice of non-feasible number for which (i) and (ii) are consistent (in a
  sense which should be clearly defined). 2^100 may be also OK."

F4. Franzen, April 1998. [READ]
- https://cs.nyu.edu/pipermail/fom/1998-April/001787.html (Franzen), 001814 (Sazonov), 001815 and 001824 (Franzen).
- Objection (Franzen): ""feasible" is a vague concept, and ordinary mathematical induction is invalid for vague
  concepts." And: "any formal system that I introduce to formalize my intuition of "0,0+1,0+1+1, and so on" will
  itself be based on that intuition."
- Reply (Sazonov): "each concrete (i.e. feasible) formal proof in a concrete formal system is rather clear (fixed,
  concrete, unambiguous). It is by this reason that formal systems serve as "neutral" relative to any philosophy or
  idea."

F5. Nelson's claimed inconsistency of P, September-October 2011. [READ]
- Nelson's announcement, 2011-09-26: https://cs.nyu.edu/pipermail/fom/2011-September/015816.html . Withdrawal,
  2011-10-01: https://cs.nyu.edu/pipermail/fom/2011-October/015832.html . Chow 015844, 015852; Avron 015894; Mehkeri
  015921.
- Withdrawal (Nelson): "Terrence Tao, at http://golem.ph.utexas.edu/category/2011/09/ and independently Daniel Tausk
  (private communication) have found an irreparable error in my outline. In the Kritchman-Raz proof, there is a low
  complexity proof of K(\bar\xi)>\ell if we assume \mu=1, but the Chaitin machine may find a shorter proof of high
  complexity, with no control over how high. My thanks to Tao and Tausk for spotting this. I withdraw my claim. The
  consistency of P remains an open problem."
- Objection to the stance (Avron): "Nelson was *not* claiming that he has shown anything of the form "there is a
  proof of `0=1' in PA using at most one million symbols." [...] Obviously, like anyone of us he was confident that
  if the outline is correct then an actual proof can be constructed out of it."
- Reply for the position (Chow): "For Nelson, math is essentially Pi^0_0. Nelson will accept statements of the form
  "T is a theorem of X" as immediately meaningful because they're Pi^0_0. (At least, he'll accept them if the proof
  has feasible length [...])".
- Left open (Mehkeri): "Is there something weaker than I\Delta_0 + \Omega_1 that proves I\Delta_0 + \Omega_1 to be
  interpretable in Q? (And what proves _that_ to be interpretable in Q, and so on?)"

F6. Chow, "Convincing Edward Nelson that PA is consistent", June 2018. [READ]
- https://cs.nyu.edu/pipermail/fom/2018-June/021062.html ; 021074 ; Avron 021075.
- Question (Chow): "What are the weakest mathematical principles that allow us to deduce "There is no PA proof of
  0=S0 shorter than 2^1000 symbols"?"
- Answer he reports from Friedman and Pudlák: "For a large family of T, including PA, Friedman established an
  n^epsilon lower bound on the length of a proof of Con(T,n) from T itself, and Pudlak established a poly(n) upper
  bound. [...] If the conjecture is true then that means there's no hope of showing someone like Nelson a proof of
  Con(PA, 2^1000) or even Con(PA, 2^100) that he "believes," because he only believes systems weaker than PRA, and
  any such "Nelson-believable" proof is going to be infeasibly large."
- Objection (Avron): "*should* an ultrafinitist be a (skeptical) formalist? Conversely: *Should* a skeptical (or even
  strict) formalist be an ultrafinitist?"

F7. Mannucci's cost per modus ponens, October-November 2006. [READ]
- Mannucci, 2006-10-30: https://cs.nyu.edu/pipermail/fom/2006-October/011048.html . Sazonov, 2006-11-04:
  https://cs.nyu.edu/pipermail/fom/2006-November/011078.html .
- Proposal (Mannucci): each modus ponens lowers a credibility value by E = 1/N. "induction = free-lunch ticket in
  resource-aware proof theory".
- Objection (Sazonov): "If you have a proof of the length like 100 above and apply any version of TTP to each
  derivation step, you will need to accumulate in some way the "credibility values" for about 100 times by some,
  basically, "uniform" and locally applied TTP. I do not see how anything like cut elimination can be grasped by such
  a procedure."

F8. The whereabouts of the ZF proof, 2005-2006. [READ]
- McCallum, 2005-10-26: https://cs.nyu.edu/pipermail/fom/2005-October/009254.html . Van Bendegem, 2005-10-27:
  2005-October/009260.html . Stolzenberg, 2006-11-04: 2006-November/011075.html . Sazonov, 2006-11-03:
  2006-November/011065.html .
- Question (McCallum): "Does anyone know where he gave the details of the proof?"
- Van Bendegem: "There is supposed to be a typescript in Russian containing the proof, but I have never seen it. I
  did write to him many years ago, but what I received was a list of publications, not the papers."
- Stolzenberg: "Re a copy of Volpin's consistency proof manuscript, I would first try David Isles in the math
  department at Tufts."
- Sazonov: "I remember his further paper with this "attempt", but, by my opinion, this was not a real proof and too
  far to generate a proof. To prove anything from "ultra-finitism" it was necessary to have it first formalised."

F9. Black and Kanovei, November 2000. [READ]
- Black: https://cs.nyu.edu/pipermail/fom/2000-November/004510.html and 004580. Kanovei 004513. Sazonov 004593.
- Objection (Black): "is there any reason at all to think that formalizations in ZFC of currently accepted proofs
  would fit into the universe?" And: "Even theories which are classically complete will come out as incomplete, since
  there will be sentences just short enough to fit into the universe, but such that neither their proof nor their
  disproof is short enough to fit into the universe."
- Reply (Sazonov): "Ultrafinitism, how I understand it, is even not a philosophy. For me it is a mathematical idea
  (like continuity) which deserves formalization and mathematical investigation."

F10. Shorter items. [READ]
- Friedman's finite Gödel theorem as he states it on the list, 2000-05-03 (one of 2000-May/003920 to 003926):
  "asymptotically, any proof in T of "T has no inconsistency of size at most n" must have size at least sqrt(n)."
- Shipman, "Infeasible inconsistency", 2020-12-13: https://cs.nyu.edu/pipermail/fom/2020-December/022393.html . He
  asks for a consistent system with a statement refutable only by an infeasible proof. Freund (022397) answers with
  Paris–Harrington instances: "not-P (being Sigma_1) is provable in each fragment I\Sigma_k of Peano arithmetic, but
  the proof is infeasible when n is much larger than k".
- Simpson against a Kolmogorov-complexity definition of feasibility, 2006-07-12 (2006-July/010642.html): "the
  Kolmogorov complexity of s is mathematically well defined only up to plus or minus O(1). Therefore, in Mannucci's
  non-asymptotic context, what do we mean by "small"?"
- Pratt, 2007-10-17 (2007-October/012063.html): "2^1024 is tiny, being the square root of the number of memory states
  of the MITS Altair 8800". He proposes a stack of six 2's as a physical bound.
- Friedman, 1998-09-16 (1998-September/002153.html), on tower-size lower bounds: "the issue of exactly how proofs are
  formalized - e.g., exactly what kinds of abbreviations are allowed - is irrelevant. That might change it to, say, a
  stack of height 998 or so." For a bound of 2^1000 the same choices decide the answer.
- Buss, 2010-02-08 (2010-February/014385.html): the references for cut-elimination lower bounds, Statman 1979 and
  Orevkov 1979, and his "Sharpened lower bounds for cut-elimination".
- Sazonov posted on FOM from 1997 to January 2013: 56 posts in 1998, 47 in 2000, 41 in 2006, one in 2013, none
  after.

### 2.2 MathOverflow and math.stackexchange

M1. The contradiction is short with cut. [READ]
- https://mathoverflow.net/questions/365425 , 2020-07-11, asked by Mirco Mannucci. Answers: Emil Jeřábek,
  https://mathoverflow.net/a/365555 ; Fedor Pakhomov, https://mathoverflow.net/a/365607 .
- Claim tested (Mannucci): "just like Parikh's feasible arithmetics, there are, as far as I see, no short proofs of
  its inconsistency without appealing to induction."
- Objection (Jeřábek): "Theorem 3: ... given a closed $L_{\exp}$ term $t$, we can construct a $Q(\exp)$-proof of
  $\theta(t)$ with $O(|t|)$ lines, each of size $O(|t|)$. In particular, we can construct a proof of inconsistency in
  $Q(\exp)+\forall x\,x<t$ with such parameters." The cuts: "$$I_{k+1}(x)\iff I_k(x)\land\forall y\:\bigl(I_k(y)\to
  I_k(y^x)\bigr).$$" His stated limit: "The argument does not work for languages including faster growing functions
  such as tetration".
- Reply, the matching bounds (Pakhomov): "The length of the least proof of contradiction in
  $\mathsf{Graham}+\forall n (n<g_{64})$ should be in between $(\log_2^*(g_{64}))^{1/N}$ and
  $(\log_2^*(g_{64}))^{N}$".

M2. "Is there any formal foundation to ultrafinitism?" [READ]
- https://mathoverflow.net/questions/44208 , 2010-10-30. Neel Krishnaswami, https://mathoverflow.net/a/44232 ;
  Timothy Gowers, https://mathoverflow.net/a/44285 .
- Objection to the cut-free route (Krishnaswami, comment): "Taking cut away is really brutal, though -- it's
  mathematics with no lemmas allowed! This is where linear logic shines: it lets you bound the size of the expansion
  from the abbreviation power of lemmas."
- Objection to the enterprise (Gowers): "if we have a classical proof that something will be the case for every n,
  what do we gain from saying (in some other system) that the conclusion of the proof holds only for every "feasible"
  n? Why not just say that the classical result is valid, and that this implies that all its "feasible
  manifestations" are valid?"
- Krishnaswami's statement of the position: "If you deny that large integers exist, then a proof that they exist,
  which is larger than the biggest number you accept, doesn't count!"

M3. Con_T(n) inside T. [READ]
- https://mathoverflow.net/questions/194979 , 2015-01-27; Jeřábek, https://mathoverflow.net/a/194984 .
  https://mathoverflow.net/questions/417484 , 2022-03-05, asked by Noah Schweber; Jeřábek,
  https://mathoverflow.net/a/417783 .
- Objection (Hamkins, comment): "Since ZFC has infinitely many axioms, and one might commonly say that an axiom can
  be proved in one step, this would mean that there are infinitely many proofs with fewer than $n$ steps".
- Reply (Jeřábek): "let me use a measure that has the property that there are only finitely many proofs of length
  $n$, namely the total number of symbols in the proof when written down as a string." Then: "the shortest proof of
  $\mathrm{Con}(T,n)$ in $T$ has length between $n^\epsilon$ and $n^c$".
- Left open (Jeřábek): "Conjecture 2: For every $S$, there is $T$ such that $p_{S,T}$ is not polynomially bounded."
  And: "we cannot prove anything about $p_{\pra,\pa}$ besides the $n^\epsilon$ lower bound." Schweber: "It's utterly
  wild to me that Conjecture 2 is open."

M4. Nelson answering in person. [READ]
- https://mathoverflow.net/questions/142669 , 2013; Nelson, https://mathoverflow.net/a/146523 ; Chow,
  https://mathoverflow.net/a/142747 .
- Nelson: "Construct a formal system F by adjoining an unary predicate symbol $\psi$, the axiom $\psi(0)$, and the
  rule of inference: from $\rm\psi(a)$ infer $\rm\psi(Sa)$ (for any term a). I think this is an adequate
  formalization of the concept of an "actual number". Is $\psi(80^{5000})$ a theorem of F? I see no reason to believe
  so. Of course, one can arithmetize F in various theories, even Q*, and prove a formula $\exists p[p \hbox{ is an
  arithmetized proof in F of } `\psi(80^{5000})\hbox{'}]$, but to conclude from this that there is a proof in F
  itself of $\psi(80^{5000})$ appears to me to be unjustified."
- Objection (Chow): "No infinite set can properly represent what Nelson believes in since he doesn't believe in
  infinite sets. But no finite set can either, because finite sets have sharp boundaries."

M5. Did Nelson accept the incompleteness theorems? [READ]
- https://mathoverflow.net/questions/378777 , 2020-12-12. Jeřábek, https://mathoverflow.net/a/378796 : "Gödel's
  second incompleteness theorem requires neither exponentiation nor "impredicative concepts". ... The theory
  $I\Delta_0+\Omega_1$ (and even weak fragments of it with more restricted induction, such as $PV_1$) is perfectly
  capable of proving the second incompleteness theorem".
- Chow, https://mathoverflow.net/a/378795 , first hand: "I once asked Nelson about the number $80\cdot 80 \cdots 80$
  where we explicitly write down $5000$ copies of $80$. He was skeptical that this was an actual number, despite the
  fact that no exponentiation is involved."
- On the 2011 outline, Will Sawin (comment at https://mathoverflow.net/questions/36693): "His proof depends on
  welding together 2^l proofs, to make one large proof. This cannot be done in bounded complexity."

M6. Long contradictions are cheap to fake. [READ]
- https://mathoverflow.net/questions/52070 , 2011-01-14.
- Objection (Alec Edgington, comment): "$T$ could contain statements $P_0, P_1, \ldots, P_n$, with $P_0$ as the
  single axiom, and rules of deduction $P_m \Rightarrow P_{m+1}$ and $P_n \Rightarrow \neg P_0$. (Similarly, any
  inconsistent theory could be turned into one satisfying your criterion, by 'stretching' the rules sufficiently.)"
- Reply (Gowers, comment): "if a theory has only very long contradictions, then I would have thought it might well
  have a structure that is in some sense "locally" a model". Mannucci, https://mathoverflow.net/a/67288 : "What is
  needed is a completeness theorem for feasibly consistent (but classically inconsistent) theories."
- math.SE, https://math.stackexchange.com/a/4722053 (2023): "$T + \{\lnot G_n\}$ is an inconsistent system with no
  proof of inconsistency shorter than $n.$"

M7. Self-verifying arithmetic. [READ]
- https://mathoverflow.net/questions/120150 , 2013-01-28; Jeřábek, https://mathoverflow.net/a/120216 .
- The asker's own objection: the result "does seem like a bit of a cheat, because it uses the fact that
  Godelization, by using numbers to represent sequences, needs very big numbers."
- Reply (Jeřábek): with proofs coded as sets the question is "whether $I\Delta_0+\Omega_1$ proves the consistency of
  the quantified propositional calculus ($G$). The answer is that this is one of the major open problems in the area,
  but it is conjectured to be false."

M8. Contraction. [READ]
- Andreas Blass, https://math.stackexchange.com/a/2867012 , 2018-07-30: "With ordinary logic, this unfortunately lets
  you prove that $2^{100}$ is feasible; some version of linear or affine logic (omitting the contraction rule) seems
  more promising."

M9. Esenin-Volpin directly. [READ]
- https://mathoverflow.net/questions/192181 , 2015-01-05, Peter LeFanu Lumsdaine asks whether anyone has read the
  Yessenin-Volpin–Hennix paper. No answer. Asaf Karagila (comment): "Read 109 pages of known ultrafinitistic
  "disproving" a well-known theorem? Pass." Lumsdaine (comment): "we need (as a community) to give attention from
  time to time to some of the more coherent "outsider" papers, and show how they are in error."
- Sergey Melikhov, https://mathoverflow.net/a/66932 , 2011: "Parikh and Sazonov have shown [...] that there exist
  "truncated" versions of PA which are contradictory due to the truncation, yet the shortest proof of contradiction
  is too long to fit within the theory".

M10. Models. [READ]
- https://mathoverflow.net/questions/199302 , 2015-03-07. The question: "Sazonov's theory is downright inconsistent
  in the classical sense (i.e. if we allow unbounded proof length), so it admits no (classical) models." Chow,
  https://mathoverflow.net/a/199335 : "it is more promising to start by modeling feasibilists ... I'm not aware of
  anyone who has done this, though."

### 2.3 n-Category Café and Azimuth

C1. "The Inconsistency of Arithmetic", John Baez, 2011-09-27. [READ via Wayback]
- https://golem.ph.utexas.edu/category/2011/09/the_inconsistency_of_arithmeti.html . Comment anchors are the page's.
- Nelson's first reply (#c039544, 2011-09-28): "I work in a fixed theory Q_0^*. ... The virtue of the Kritchman-Raz
  proof of that theorem is that one needs only consider proofs of fixed rank and level, and finitary reasoning leads
  to a contradiction."
- Objection (Tao, #c039547, 2011-09-28): "the conceptual error here is to believe that the quantity $l=l(T)$ provided
  by Chaitin's theorem is monotone in the sense that if a given $l$ works for a theory $T$, then it would also work
  for all restricted subtheories of $T$. This is not the case, because a subtheory can in fact be much more
  complicated than the original theory in the sense that it requires a much longer proof verifier."
- Reply (Nelson, #c039590, 2011-10-01): "You are quite right, and my original response was wrong. Thank you for
  spotting my error. I withdraw my claim."
- Daniel Tausk found the same error independently (#c039554). Richard Heck (#c039532): "Q*_0 is not "slightly weaker"
  than PA but vastly weaker than PA."

C2. "Insanely long proofs", John Baez, Azimuth, 2012-10-19. [READ]
- https://johncarlosbaez.wordpress.com/2012/10/19/insanely-long-proofs/ .
- Claim: "This statement has no proof in Peano arithmetic that contains fewer than $10^{1000}$ symbols. ... It's
  provable in Peano arithmetic, but its proof contains at least $10^{1000}$ symbols."
- Objection (Chow, comment of 2020-07-25): "John, doesn't your proof as stated assume more than the consistency of
  PA? It seems to assume that theorems of PA are true; i.e., that PA is sound, not merely consistent."
- Reply (Michael Weiss, 2020-07-29): "Tim, you're right, but I believe Rosser's trick works here".
- The upper bound is not in the post. Pakhomov, https://math.stackexchange.com/a/3384360 : the shortest proof has
  length "$g(n)=n^{\Theta(1)}$".

### 2.4 Hacker News

- "BusyBeaver(6) Is Quite Large", 2025-06-28. [READ] Position (https://news.ycombinator.com/item?id=44407818):
  "consistency statements may have no definite truth value, if the hypothetical proof of an inconsistency would be
  too large. [...] But that principle also presupposes the existence of arbitrarily-long proofs." Objection (jerf,
  https://news.ycombinator.com/item?id=44407952): "concretely declaring that nothing could possibly exist that
  doesn't fit into our universe is a philosophical statement, not a mathematical one." Reply
  (https://news.ycombinator.com/item?id=44408035): "The ultrafinitist would deny that the formalism keeps capturing
  truth past where we've verified it to be true, or some unknown distance farther."
- "Opinions of Doron Zeilberger", 2024-01-19. [READ] Objection (https://news.ycombinator.com/item?id=39059096): "I
  find Zeilberger's contention to be hard to reconcile with the observation that there is a < 8,000 state (one-tape,
  two-symbol) Turing machine whose behaviour cannot be proved in ZFC".
- The Nelson threads (https://news.ycombinator.com/item?id=3050498 , 2011-09-28;
  https://news.ycombinator.com/item?id=28204040 , 2021-08-16) carry no new mathematics. [READ]

### 2.5 LessWrong and reddit

- "Exponentiation goes wrong first", 2010-12-14. [READ]
  https://www.lesswrong.com/posts/JA3n4pKeFgw9svdhA/exponentiation-goes-wrong-first . Objection (Eliezer Yudkowsky,
  comment): "Nelson believes that one can prove that Peano arithmetic has no models. He does not believe one can
  prove that Peano arithmetic minus induction has no models. That... is a very strange combination of beliefs." Reply
  in kind (Douglas_Knight, comment): "There are formal systems that can't construct exponentiation but still have
  weak versions of induction. ... Ultrafinitists like Nelson appear to want something even more restrictive, but they
  refuse to talk in this language, so it's hard to tell."
- reddit r/math. [READ, high-score comments only] Ten comments matched. None has a technical objection. The top one
  is the Friedman anecdote copied from Scott Aaronson's blog.

### 2.6 Russian-language

- Yu. A. Neretin, «Золотому веку не бывать!», http://www.mat.univie.ac.at/~neretin/misc/1968plus.html : see
  `sources/09-neretin-2013.md`. His assessment [READ]: «никаких результатов, кроме "важных" (доказательства которых
  предполагалось предъявить в будущем, и которые якобы были предъявлены 3 десятилетия спустя), в сочинениях
  Есенина-Вольпина по новой логике не было.»
- dxdy.ru, «О множестве всех неосуществимых натуральных чисел», 2006-08-28 to 2006-09-28, 50 replies. [READ]
  https://dxdy.ru/topic3753.html . The proponent (Котофеич) writes axioms he attributes to Volpin: «1)(а) 0 есть
  осуществимое натуральное число. (б) для любого n если O(n) то O(n+1). 2) существует по крайней мере одно
  неосуществимое натуральное число Q.» Objection (Someone, 2006-08-31): «Всё равно Вам сформулированных двух аксиом
  даже вместе с аксиомами Пеано не хватит, чтобы получить Лемму 1. Там ещё что-нибудь нужно ... И с аксиомами
  индукции нужно поосторожнее, а то вместо натурального ряда какой-нибудь уродец выйдет.» Reply (Котофеич): «Лемма 1
  есть у Вольпина без доказательства и доказывается как и в обычном NSA например у Дэвиса». Nobody in the thread
  mentions Parikh, Sazonov or the length of the derivation.
- tiphareth (M. Verbitsky), «ультрафинитизм», 2004-09-16. [READ]
  http://imperium.lenin.ru/~verbit/LJ/tiphareth/2004/9/492112.html . «Из ультрафинитизма можно получить много
  полезных следствий, например опровергнуть теорему Геделя о неполноте.» A commenter (annutka, 2004-09-19) reports a
  talk at Nagorny's seminar about five years earlier: «всю математику можно построить на числе 27 роль которого
  совершенно недо оценивается современными учеными». Another (kouzdra) points to Vopěnka: «Если можно
  релятивизовать бесконечные мощности, то логично попытаться сделать тоже самое и с конечными.»
- dxdy.ru, george66, 2018-03-20. [READ] https://dxdy.ru/post1298659.html#p1298659 . «Как учил Есенин-Вольпин: возьмём
  промежуток времени от чьего-то рождения до настоящего момента и будем вычитать секунду за секундой. Дойдём ли мы
  когда-нибудь до нуля? Кто-нибудь доходил? Какой опыт нас в этом убеждает?»
- «Непротиворечивость в ультраинтуиционизме», a book chapter on a lecture-notes site, author not shown. [READ]
  https://lektsii.com/2-71356.html . The clearest Russian account found of why A and ¬A need not give a
  contradiction: «возможны ситуации, когда формулы A и Ø A обе доказаны (получены), но это не влечет доказуемости
  произвольной формулы, поскольку правила всей теории не допускают отождествления A в обоих вхождениях». «Ни
  транзитивность, ни симметрия, вообще говоря, не предполагаются».
- S. L. Katrechko, «Теорема Геделя о неполноте: говорит ли она о неполноте математики?», Respublica Literaria 4
  (2023) no. 4, 82-87, DOI 10.47850/RL.2023.4.4.82-87. [READ] The only recent Russian paper found that uses the 1995
  "formuloid" idea. No formal content.

## 3. What nobody has done

Each line says what was searched.

1. No mechanisation of Parikh's Theorem 2.2a or 2.2b, of Sazonov's Metatheorem for FEAS, or of any feasibility
   predicate with a checked proof-length bound. Searched GitHub, arXiv, a bibliographic catalogue and the web; also
   every MathOverflow, math.SE, Hacker News and LessWrong item matching ultrafinitism, feasible numbers or Parikh.
   The nearest is Lean Foundation's Gödel-number bound (1.7).
2. No mechanisation of Pudlák's bounds on Con_T(n), of the S^1_2 or PV witnessing theorems, or of Parikh's theorem
   for IΔ0. Same searches; Coq and Isabelle searches for bounded arithmetic returned nothing.
3. No proof checker whose derivability judgement carries a step or size budget and has been run on a feasibility
   theory. Gajda's logic puts a budget in the judgement and has no implementation that was found.
4. No explicit short derivation of the contradiction, written out line by line, in print or in a forum. Friedman
   says it exists (F1, F2), Sazonov agrees, Jeřábek and Solovay give the construction with O-bounds, Dean gives
   6·⌈log2 m⌉ + 6 for the Fitch system. `artifact/feas.py` is the only checked instance found.
5. No exact minimum for the shortest refutation of F(0), F(x)→F(Sx), ¬F(2^1000) in any fixed calculus. Only upper
   bounds and asymptotic lower bounds.
6. No fixed axiom list for FEAS_0, and no rigorous account of the abbreviation mechanisms Sazonov allows. His 1995
   paper says so; nothing later supplies it.
7. No check of Sazonov's Herbrand argument by anyone else. No FOM or StackExchange post recomputes it or disputes his
   constant by name.
8. No published answer to Parikh's question whether the F-theories shorten proofs of F-free theorems. Carbone cites
   her own unpublished "No speed-up for the non-standard theory of feasible numbers" (1996).
9. No semantics for feasibly consistent theories. Mannucci asks for "a completeness theorem for feasibly consistent
   (but classically inconsistent) theories"; Chow proposes modelling the feasibilist and knows of no one who has.
10. No reconstruction of the 1961 ZF sketch by anyone who claims to have followed it. Heyting: "the reviewer was not
    able to reconstruct its details from the author's indications." Nobody on FOM from 1997 to 2023 describes the
    argument.
11. Kreisel's "less ambitious programme" of 1967, a system for F(x) "valid only if the rules are applied but a
    feasible number of times", was not taken up under that description by anyone found.
12. Whether a weak theory can prove Con(PA, n) in size polynomial in n is open and equivalent to the non-existence of
    optimal propositional proof systems (M3).

## 4. Not found

- The late multi-volume manuscript. Esenin-Volpin in 1995 dates the finitary proofs to 1979-1988, calls the work
  «увесистый том» (and hardly only one) and says «Публикация такого материала по меньшей мере затруднительна». No
  source gives a location. Stolzenberg points to David Isles at Tufts. Van Bendegem heard of a Russian typescript
  and never saw it. Neretin says the volumes «в каком-то виде появились (но MathSciNet их не видит)» and gives no
  pointer. Two archival deposits were found, neither described as holding logic manuscripts: Hoover Institution, "A.
  S. Esenin-Vol'pin papers, 1903-2010", 3 manuscript boxes, acquired 2016
  (https://oac.cdlib.org/findaid/ark:/13030/c80k2f66 [READ]), and Memorial Moscow, fond 120 [ABSTRACT, snippets
  only]. The only size figure is a search snippet of a tiphareth comment, «страниц на несколько тысяч»
  (http://lj.rossia.org/users/tiphareth/919285.html [ABSTRACT]); the page itself could not be fetched.
- The origin of Friedman's 2^100 anecdote before 2002. The earliest written version found is his "Philosophical
  Problems in Logic", Philosophy 532, Princeton, Lecture 1, dated 9/25/02
  (https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/Princeton532-1pa84c4.pdf [READ]): "I raised just
  this objection with the (extreme) ultrafinitist Yessenin Volpin during a lecture of his. [...] Sure, he was
  prepared to always answer yes, but he was going to take 2^100 times as long to answer yes to 2^100 then he would to
  answering 2^1." He does not say which lecture or when. All 23,813 FOM messages were searched: it is not on the list
  before 2016-03-17, when Kreinovich's death notice pasted it from Wikipedia
  (https://cs.nyu.edu/pipermail/fom/2016-March/019565.html). Aaronson's blog cites the lecture notes on 2006-07-23
  (https://scottaaronson.blog/?p=103). The next page of the same lecture, which is not quoted elsewhere, says of
  short proofs of huge objects: "The only way to get such huge objects out of such small proofs and such weak axioms
  is to be using the cut rule over and over again. Whoops! I don't know if you can reduce this to, e.g., a single
  cut, and at what cost."
- Tifaret's remark that reading the volumes is like counting to a trillion, which Neretin attributes to him, in a
  fetched page.
- The table of contents of the 1999 volume «Философия. Логика. Поэзия. Защита прав человека: Избранное» (РГГУ, ISBN
  5-7281-0266-2, 452 pp.). A 2021 paper cites «Анализ потенциальной осуществимости» from it, so the 1959 paper is
  reprinted there [ABSTRACT].
- The 1993 «Семиотика и информатика» and 1996 «Вопросы философии» texts online, and any 2012 collected edition.
- An obituary with mathematical content in Notices AMS, the ASL Newsletter or УМН. The Троицкий вариант piece has
  none. mathnet.ru was unreachable when the obituary search ran.
- A paper by Sazonov titled "An inquiry into the feasibility concept". It is not on his page, in Crossref or on
  arXiv.
- Tao's original Google+ post on Nelson's outline. Only Baez's relay in the Café thread was read.
- A reply by Friedman to Sazonov's 2006 axioms, and any technical exchange between Sazonov and Podnieks or Tait.
- LiveJournal discussion by other Russian mathematicians, anything in fido7.ru.math, and remarks by Kolmogorov,
  Markov, Shanin or Kushner on ultra-intuitionism. Not searched: about 390 Usenet messages in sci.logic and sci.math
  that mention Volpin.
- DOIs or URLs for Gavrilenko 1984, Van Bendegem's 1994 Logique et Analyse paper, Paris–Dimitracopoulos 1982 and
  Bernays 1935.
- Texts of Lavine, Vopěnka's book, Feng Ye, Visser and Ferreira–Ferreira. They stay [MEMORY].
