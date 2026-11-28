# Ésénine-Volpine 1961, «Le programme ultra-intuitionniste des fondements des mathématiques»

**Citation.** A. S. Ésénine-Volpine (Moscou), «Le programme ultra-intuitionniste des fondements des mathématiques», in
*Infinitistic Methods. Proceedings of the Symposium on Foundations of Mathematics, Warsaw, 2–9 September 1959*,
Pergamon Press, Oxford / Państwowe Wydawnictwo Naukowe, Warszawa, 1961, pp. 201–223. MR0147389 (Heyting),
Zbl 0134.00901 (Kreisel), JSL 32 (1967) 517 (Kreisel and Ehrenfeucht).
**Text.** `/Users/ember/paperbin/esenine-volpine1961-le-programme-ultra-intuitionniste-des-fondements-des-mathematiques.pdf`,
a scan from Yu. Neretin's collection (http://www.mat.univie.ac.at/~neretin/esenin/varshava-ev.pdf). The PDF's own text
layer is French read by a Cyrillic OCR and is useless; the `.txt` beside it is a fresh tesseract `fra` pass, good for
prose, unreliable for formulas and indices (10¹² comes out as "102", "10*°", "10%"). Formulas below were restored from
context and are marked ⟨…⟩ where a symbol was restored.
**Read.** Full text, all 23 pages, in French.

This is the only place where the consistency argument for ZF is printed with its numerical parameters. Version 3 of
five in Neretin's count (1959, 1960, 1961, 1970, 1981).

## What it says

### The aim and the first reduction (pp. 201–202)

> Mon but principal est de démontrer la non-contradiction du système formel ZF de Zermelo-Fraenkel (p. 201)
> [My main aim is to prove the consistency of the formal system ZF.]

ZF⁻ is ZF without extensionality, with equality in the replacement schema replaced by coextensionality-and-same-
membership. He states without proof: if ZF⁻ is consistent so is ZF (and likewise for Z); neither system has choice or
foundation.

The proof-length idea comes next, as a *reduction of consistency to a lower bound on proof length*:

> En admettant la non-contradiction de l'arithmétique, on peut démontrer celle de la théorie qu'on obtient de ZF⁻ en
> rejetant l'axiome de l'infini … donc il suffit de démontrer que si ce système est non-contradictoire, le système ZF⁻
> l'est aussi. Pour cela, il suffit de prouver que les longueurs des démonstrations du finitude des ensembles C_l,
> définis explicitement par ∀z(z ∈ C_l ≡ z = a₁ ∨ … ∨ z = a_l), croissent indéfiniment avec l. (pp. 201–202)
> [Granting the consistency of arithmetic one can prove that of ZF⁻ without infinity … so it suffices to prove that if
> that system is consistent, so is ZF⁻. For this it suffices to prove that the lengths of the proofs of the finiteness
> of the sets C_l, explicitly defined by ∀z(z ∈ C_l ≡ z = a₁ ∨ … ∨ z = a_l), grow without bound with l.]

(If infinity were refutable from the other axioms, "every set is finite" would have one fixed proof, and finiteness of
each C_l would follow in a bounded number of further lines.)

> Ce problème des longueurs des démonstrations me semble bien intéressant pour lui-même. Mais, grâce aux difficultés
> liées au second théorème de K. Gödel, toute solution positive de ce problème exige que l'on sorte du domaine des
> raisonnements formalisables dans ZF (p. 202)
> [This problem of lengths of proofs seems to me interesting in itself. But, because of Gödel's second theorem, any
> positive solution requires leaving the domain of reasoning formalisable in ZF.]

### The criticism (pp. 202–205)

Four "traditional" assertions he does not accept (p. 202): (a) categoricity of the natural series 0, 0′, 0″, …;
(b) total +, ·, exponentiation on a natural series; (c) induction from n to n+1; (d) "la forme suivante du modus
ponens: ⊢A et ⊢A⊃B entraînent ⊢B (mais j'admets (A, A⊃B) ⊢ B)" [this form of modus ponens: ⊢A and ⊢A⊃B entail ⊢B (but I
accept (A, A⊃B) ⊢ B)].

> J'ai été amené à ces doutes en réfléchissant sur les causes de la conviction commune que les assertions de la forme
> A(0) & ∀a(A(a) ⊃ A(a+1)) ⊃ A(10¹²) sont vraies. On parle alors d'habitude de la possibilité d'employer 10¹² fois la
> règle du modus ponens. Il est clair qu'il y a là une idéalisation très forte de notre idée de possibilité. (p. 203)

> je tiens pour possible l'introduction de la notion bien naturelle de «nombre réalisable» (ou exécutable) —
> c'est-à-dire tel qu'il y ait quelqu'un qui puisse compter jusqu'à lui. (p. 203)
> [the quite natural notion of "feasible number" (or executable): one such that there is someone who can count up to it.]

Definition (p. 203): a *suite naturelle concrète* is any discrete process, real or imagined, with an initial event 0,
after each event b an immediately following event b′, a′ = b′ implies a = b, and ¬(0 = b′) for all b. Its events are
*nombres naturels concrets*; ′ is the *opération menante*.

> Un bon exemple de suite naturelle concrète est fourni par le procédé K dont les événements sont les pulsations de
> mon cœur dans mon enfance. (p. 203) [… the process K whose events are the beats of my heart in my childhood.]

Comparison (p. 203): 0₁ and 0₂, 0₁′ and 0₂′, … are *équivalents*; K₁ is *not longer* than K₂ if every number of K₁ has an
equivalent in K₂; K₂ (or a number z of K₂) is *explicitement plus longue* than K₁ if moreover z has no equivalent in
K₁. Pairing the two series "only yields the construction of a third concrete natural series".

On addition (p. 204): Landau's construction in *Grundlagen der Analysis* proves by induction that for each b a function
n ↦ n+b exists, then forms a two-variable function by composition; the assumption that composition is always possible
is of the same kind as the assumption that sums exist: "il y a ici une petitio principii". Hence +, ·, exponentiation
are partial on concrete natural series, and "il n'est pas évident que dans chaque suite naturelle concrète il y ait un
nombre équivalent à 10¹² — et, en effet, il n'y en a pas dans la suite mentionnée K".

On detachment (pp. 204–205): the rule "⊢A, ⊢A⊃B give ⊢B" "présuppose que les démonstrations sont toujours indépendantes
et ne peuvent pas empêcher l'une l'autre" [presupposes that proofs are always independent and cannot obstruct one
another]. Without it, ⊢A and ⊢B can hold while ⊢A&B fails; "Dans le cas où B coïncide avec ¬A, cela signifie que les
formules A et ¬A sont démontrables et A & ¬A ne l'est pas. Cette circonstance a réellement lieu dans quelques variantes
des théories que je développe." A theory is called contradictory only if some A & ¬A is provable.

### What is assumed (p. 205)

> J'admets le postulat Trad qui consiste dans l'existence d'une suite naturelle N telle que l'opération 2ⁿ soit partout
> définie dans N et qu'on puisse l'itérer un nombre quelconque de fois de N. Je n'insiste pas sur la validité de ce
> postulat et c'est pourquoi j'admets que les résultats que l'on peut obtenir de cette manière n'ont qu'une valeur
> relative.
> [I admit the postulate Trad: there is a natural series N on which 2ⁿ is everywhere defined and can be iterated any
> number of times of N. I do not insist on the validity of this postulate, and therefore I admit that the results
> obtainable this way have only a relative value.]

So the 1961 result is announced as *relative to Trad*, a series closed under iterated exponentiation.

### The target system (pp. 205–206)

Axiom (A): "Dans le continu il existe un ensemble U qui n'est équivalent à aucun nombre naturel et à aucune partie
propre de cet ensemble" [in the continuum there is a set U equivalent to no natural number and to no proper part of
itself] — an infinite Dedekind-finite set of reals; (A) refutes choice in ZF. ZF_i⁻ is ZF⁻ with the general excluded
middle removed, with ¬¬x = y ⊃ x = y and ¬¬x ∈ y ⊃ x ∈ y added, and ∨, ∃ replaced by their negative translations. S is
ZF_i⁻ + (A)_i. Consistency of S gives that of ZF⁻ and ZF "en répétant la démonstration de K. Gödel" for classical
relative to intuitionistic arithmetic.

### The construction (pp. 206–209)

> Soit S un système contradictoire contenant une contradiction de longueur l₀ (la longueur étant définie comme le
> nombre d'occurrences des formules). Je pose l = 2^(l₀+k), où k est une constante qui ne surpasse pas 50. Je cherche
> un modèle où tous les théorèmes de S, dont la longueur de la démonstration est ≤ l₀, soient des affirmations vraies.
> Je suppose que l₀ appartient à N — sinon je ne sais rien. (p. 206)
> [Let S be contradictory with a contradiction of length l₀ (length = number of occurrences of formulas). Put
> l = 2^(l₀+k), k a constant not exceeding 50. I look for a model in which all theorems of S with proofs of length ≤ l₀
> are true. I suppose l₀ belongs to N — otherwise I know nothing.]

- K_l: the series whose events establish, for numbers m of N, that ∃a(m < a·l) with a ranging over the numbers of N
  equivalent to numbers of K; "en comptant, pour ainsi dire, chaque événement de K l fois de suite" [counting each
  event of K l times in a row]. (The sign in "≤ l₀" above and this definition were read from the page image; p. 215
  restates the claim with "< l₀".) K is explicitly shorter than 10¹², so K_l is explicitly shorter than 10¹²·l. "La propriété essentielle de K_l
  consiste en ce que le nombre l est ajoutable pour cette suite": for each a of K_l, a + l exists. Initial event α₁,
  leading operation p(α).
- D_l: a branching process with initial events a₀, a₁, …, a_{10¹²·l} and leading operations [x] and x + z (z of the form
  [y] or a_i). "Je postule que tous les fils de D_l sont isomorphes à N."
- Membership on D_l ∪ K_l by a primitive recursion over the process (p. 207, checked against the page image):
  (1) α_i ∈ a_i; (2) x ∈ [x]; (3) x̃ ∈ y + z ≡ x̃ ∈ y ∨ x̃ ∈ z; (4) nothing else. Reading: [x] is {x}; + is union with a
  singleton or an atom; the atom a_i has as its only member the i-th event α_i of K_l (p. 209: "je pose {α_i} = a_i,
  {x} = [x] et {xy} = {x} ∪ {y}"). K_l is shorter than 10¹²·l, so for the large indices there is no α_i and the atom is
  empty: "tous les a_j avec les indices j bien grands étant des «ensembles vides»" (p. 208). D_l is the hereditarily
  finite sets over 10¹²·l + 1 atoms of which an initial part, with no determinate end, are singletons of numbers and
  the rest are empty and pairwise coextensive. This is why extensionality had to be dropped first.
- T(D_l, K_l): two alphabets of variables (for K_l and D_l), "termoïdes" built from them; a constant termoïde is a
  *terme* only if it denotes an event that actually appears in D_l or K_l. Axioms: true closed atomic formulas and the
  closed axioms of the intuitionistic predicate calculus. Rules: modus ponens, the quantifier rules, and Carnap's rule
  (Ca): from A(t₀), A(t₁), …, A(t_i), … for all terms t_i denoting admissible values, infer A(x).
- Metatheory: the "postulat de la N-réalisabilité" — metatheoretic operations (forming termoïdes, formulas, iterating)
  can be applied any number of times of N.
- The infinity axiom, stated as "there is a set equivalent to a proper part of itself", "est satisfait par l'ensemble
  I = a₀ + a₁ + … + a_{10¹²·l}" (p. 209). For (A) (p. 209, checked against the page image): "la suite K étant explicitement
  plus courte que ½·10¹², K_l est explicitement plus courte que ½·10¹²·l"; V = {a_{½·10¹²·l+1}, …, a_{10¹²·l}} (atoms
  safely in the empty tail); W = {α₁, …, α_{40+l}} ("le nombre 40 étant un nombre de K, l'événement α_{40+l} existe dans
  K_l"); R = all subsets of W in the traditional sense, of power 2^(40+l) > ½·10¹²·l; U ⊆ R equinumerous with V. The
  constant 40 is there because 2⁴⁰ > ½·10¹². U has power ½·10¹²·l, "plus grande que tout α_i", so U is equivalent to
  no natural number of the model. "Ce qui est essentiel dans ce raisonnement, c'est la circonstance qu'en le poursuivant nous
  n'avons rien à faire avec la «queue» indéfinie de la suite K_l" [what is essential is that in carrying it out we have
  nothing to do with the indefinite "tail" of K_l], "tandis que tous les paradoxes qu'on peut attendre dans cette
  théorie sont liés à la difficulté qu'il y a à constater si l'on n'est pas sorti de cette queue".

### Body and soul of a proof (pp. 208–214)

A tree built from axioms and rules is a *corps de démonstration*. Each closed quantifier axiom ∀xA(x) ⊃ A(t) or
A(t) ⊃ ∃xA(x) is *accompanied* by a substitution arrow t → x; arrows are inherited down the tree; arrows compose:
(t → x) × (φ(x) → y) = φ(t) → y. A body has a *soul* (âme) iff:

> I. Tous les termoïdes qui figurent dans P sont des termes.
> II. [for every finite set F of arrows accompanying formulas of P whose power belongs to N, in the closure F̄ of F
> under iterated products along the tree order] tous les termoïdes qui figurent dans F̄ sont des termes.
> III. Il faut que pour le corps P il existe une analyse prolongée sur les flèches accompagnant les formules de P … [with
> identifications symmetric and transitive, and, for every finite part Q of P, along each thread the indices i of the
> atoms a_i that get identified with {a_i}] ne peuvent pas ne pas être bornés dans K_l. (pp. 211, 213–214)

Condition II is "l'usage juste des termes et des variables"; condition III is the "genetic" one: "il ne peut être
question de l'identification de deux événements avant leur apparition" (p. 212). "La transitivité et la symétrie de
l'identité ne sont pas présupposées" (p. 213). A body with a soul is a *démonstration*.

> Il peut arriver que la formule de la forme A & ¬A soit démontrable sans qu'il soit possible de prolonger l'analyse de
> la démonstration sur l'identification de deux A au sens de la condition III. (Rappelons que l'axiome A ⊃ (B ⊃ A & B)
> n'exige pas l'identification de A et B!) Une telle contradiction est appelée contradiction apparente. Tel est, par
> exemple, le cas où A exprime que l'ensemble {a₀} + {a₁} + … + {a_{10¹²·l}} est fini. … Évidemment j'admets ici une
> espèce nouvelle de sémantique qui lie le sens d'une formule à son occurrence dans la démonstration. (pp. 214–215)

### The claim (p. 215)

> Tous les théorèmes du système formel S qui admettent une démonstration de longueur < l₀ sont aussi des théorèmes de
> la théorie T(D_l, K_l) — donc aussi d'une partie F(D_l, K_l) de cette théorie où il n'y a pas de contradictions
> apparentes. Ici la «longueur» peut signifier le nombre d'occurrences des formules. Le nombre k dans la définition de l
> est la longueur de la démonstration de l'axiome de l'infini dans F(D_l, K_l).
> Il s'ensuit que le fait que l'ensemble U (ou R) usé dans la démonstration de (A) dans T(D_l, K_l) est fini ne peut pas
> être démontré dans S par une démonstration de longueur < l₀. Donc la longueur minimale d'une démonstration dans S du
> fait que l'ensemble C_l = {a₁, …, a_l} est fini croît au moins comme lg₂ l − 40.

F(D_l, K_l) is then specified by clauses A–H (pp. 215–217): inductive axioms limited to intuitionistic logic, the
defining formulas of the primitive functions, and an induction rule (Γ) over the generators of D_l whose premises may be
accompanied only by arrows of four listed shapes (b1–b4); atoms a_i used in inductive axioms must have
i ≤ 40 + l or i > ½·10¹²·l (c1); E: admissible termoïdes for K_l-variables contain at most l₀ symbols p; G: "le nombre
des formules dans R ne surpasse pas l₀ + k − 1"; H: at most l₀ distinct variables. "Elle a devant T(D_l, K_l) l'avantage
que dans F(D_l, K_l) on peut considérer les démonstrations du point de vue traditionnel finitiste."

### What he says is missing (pp. 217–221)

> Il est probable que tous les théorèmes de F(D_l, K_l) sont aussi des théorèmes de T(D_l, K_l). … D'ailleurs la
> vérification complète de la condition III est bien compliquée et exige quelques considérations sur l'ordre partiel
> dans F̄, que je ne peux pas discuter ici. Faute de quelques définitions, il y a encore une lacune que je comble
> plutôt par l'intuition que par des raisonnements complètement explicites. Mais je n'insiste pas sur mon affirmation à
> propos de F(D_l, K_l). (pp. 217–218)

Two "sources de doutes" (pp. 218–220). (1) The force of intuitionistic logic itself: Kleene's and Kolmogorov's
interpretations "ne me semblent plus convenables et il ne me reste qu'une interprétation psycholinguistique"; ex falso
is avoided in the metatheory and ¬A read as A ⊃ f with f := α₁ = α₂. (2) Long arguments: lengths of convincing
arguments form a concrete series J, "explicitement plus courte que K. Mais la justification de la règle de Carnap
demande qu'elle soit isomorphe à N". To meet this he says he has built a theory of partial recursive functions over
D_l and K_l, Gödel-numbered in N, a realizability notion after Kleene §82 and "l'analogue du théorème de R. J. Nelson:
chaque formule démontrable dans F(D_l, K_l) est réalisable", the computation done by a machine that "diffère
essentiellement de la machine de Turing par ce que pour y introduire un nombre de K_l il faut attendre son apparition".

> je me sens incapable de démontrer la justesse de mon analyse; c'est pourquoi je propose de considérer l'hypothèse
> qu'aucune condition nécessaire n'a été omise et que les énoncés de mes conditions ont été corrects comme un postulat
> nouveau que j'appelle postulat de mon irréprochabilité. Sa force convaincante ne surpasse pas celle de la thèse de
> A. Church. (pp. 220–221)
> [I feel unable to prove the correctness of my analysis; therefore I propose to regard the hypothesis that no
> necessary condition has been omitted and that my conditions were stated correctly as a new postulate, which I call
> the postulate of my irreproachability. Its convincing force does not exceed that of Church's thesis.]

Extensions claimed (p. 221): with a third series N₁ explicitly longer than N, relative consistency of ZF + (A) + an
inaccessible; with N₁, N₂, … several inaccessibles. "Mais je n'ai pas encore développé la technique nécessaire."

> Le programme ultra-intuitionniste des fondements des mathématiques consiste avant tout dans la justification du
> postulat «Trad» … Ce n'est qu'alors qu'on pourra considérer les démonstrations obtenues comme définitives. (p. 221)

Remarques 1–5 (pp. 221–223) add: the order on arrows; that quantifier-axiom terms may be assumed to contain at most
one p; extra clauses (I)–(K) giving F₁(D_l, K_l) in which "les contradictions apparentes sont impossibles"; and a
clause (L) "ajouté en cours d'épreuves" [added in proof] found necessary for axiom (A).

## The argument as a list

1. Con(ZF⁻) ⇒ Con(ZF). Stated, not proved here. (Kreisel's Zbl review points to Scott 1961 for a thorough treatment.)
2. Con(S) ⇒ Con(ZF⁻), S = ZF_i⁻ + (A)_i, by negative translation. Stated.
3. Assume Trad and a contradiction in S of length l₀ ∈ N. Put l = 2^(l₀+k), k ≤ 50.
4. Build K_l (shorter than ½·10¹²·l, closed under +l) and D_l (hereditarily finite sets over the atoms a₀ … a_{10¹²·l},
   a_i = {α_i} while α_i exists in K_l, empty beyond).
5. Define T(D_l, K_l): intuitionistic logic, true atomic axioms, Carnap's rule; proofs are bodies with souls (I–III).
6. **Lemma A (asserted):** every S-theorem with a proof of fewer than l₀ formula occurrences has a proof in
   F(D_l, K_l) ⊆ T(D_l, K_l). Infinity is witnessed by the set of all atoms. Verification of III "bien compliquée",
   with "une lacune".
7. **Lemma B (asserted):** F₁(D_l, K_l) has no apparent contradictions, and T(D_l, K_l) proves no real one. Supported by
   the realizability theorem, itself asserted, whose proof again needs analogues of I–III.
8. Hence no contradiction of length l₀ in S.

Steps 6 and 7 are where something unstated is needed; the author says so and covers it by the postulate of
irreproachability. Step 3's Trad is declared an unjustified hypothesis.

## What is unclear or disputed

- **Where the length enters.** The only use of l₀ is l = 2^(l₀+k) and clauses E, G, H. No argument is printed for why
  2^(l₀+k) atoms suffice. Kreisel and Ehrenfeucht: he "seems to imply a specific conjecture on the size … as a function
  of the number l of formulas occurring in d, namely 2^(l+50), which does not seem plausible".
- **A pseudo-model per derivation exists trivially.** Kreisel–Ehrenfeucht (after Ville): put the derivation in the
  ε-calculus; the conjunction of its formulas is satisfiable by hereditarily finite sets if ZF is consistent. "What is
  problematic … is not the existence … of such finite 'pseudo-models', but the principles needed to establish them."
- **Gödel II.** Trad plus N-realizability, formalised naively, is a fragment of arithmetic with exponentiation; the
  argument then cannot prove Con(ZF). Whatever exceeds ZF must sit in conditions I–III, the notion "terme", and the
  comparison of K with N; none is axiomatised. Kreisel (Zbl): the axioms for "feasible" he could find "are reducible to
  arithmetic".
- **10¹² or ½·10¹².** Page 206 says K is explicitly shorter than 10¹², page 209 that it is shorter than ½·10¹². The
  construction on p. 209 needs the second.
- **The role of 10¹² and of the heartbeats.** Geiser's MR review of the 1970 paper says the "heuristic device used in
  EV1 to produce a natural number series with fewer than 10¹² elements is not necessary". In 1961 the number does work:
  it bounds K, hence K_l, and the half-way index ½·10¹²·l separates the certainly-empty atoms V from the rest.
- **Stated lower bound.** "croît au moins comme lg₂ l − 40" is a lower bound on the number of formula occurrences in
  an S-proof that an explicitly listed l-element set is finite. As a statement about ZF-proofs counted in lines it is
  a precise conjecture; see `QUESTIONS.md` Q7.
- Pages 207 and 209 were checked against the page images; the indices in clauses b4(a) and c1 (pp. 216) were not and
  are given as the OCR has them.

## What a kernel that counts should take from it

- Two judgements, not one: *body* (a derivation tree, syntactically checkable) and *soul* (a certificate that every
  termoïde occurring in the closure of the substitution arrows denotes, and that the identifications needed by each
  cut are available). A checker can carry the set of arrows t → x per node and compute the closure under composition;
  the size of that closure is a concrete cost measure which blows up exactly where cut-elimination does.
- "⊢A and ⊢B do not give ⊢A&B without an identification" is a rule shape: conjunction-introduction and detachment take
  an explicit *identification witness* for the shared formula, and the witness has a cost (number of symbol
  comparisons, or the positions in a bounded series at which the compared occurrences appeared).
- The reduction on pp. 201–202 is a clean target that needs none of the philosophy: lower bounds, in number of lines,
  for proofs in (ZF − Inf) of "C_l is finite" as l grows.
- The model D_l is finite and small enough to implement for tiny parameters: hereditarily finite sets over m atoms,
  the first j of them singletons of numerals and the rest empty, with j hidden from the theory; one can test which ZF⁻ axioms hold for which quantifier-rank and term-depth bounds.
