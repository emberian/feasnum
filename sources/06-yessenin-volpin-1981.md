# Yessenin-Volpin 1981, "About infinity, finiteness and finitization (in connection with the foundations of mathematics)"

**Citation.** A. S. Yessenin-Volpin, "About infinity, finiteness and finitization (in connection with the foundations of mathematics)", in F. Richman (ed.), *Constructive Mathematics* (Proceedings, New Mexico State University, Las Cruces, 1980), Lecture Notes in Mathematics 873, Springer, 1981, pp. 274–313. DOI 10.1007/BFb0090740.
**Text.** `/Users/ember/paperbin/yessenin-volpin1981-about-infinity-finiteness-and-finitization.pdf` (+ `.txt`). 40 pdf pages; pdf page n is printed page 273+n. The volume reproduces a typescript with hand-drawn quantifiers, arrows, tildes and underlines. The text layer is OCR with letter-spaced words (plain `grep` fails; strip spaces first) and with nearly every formula destroyed. The paper's internal cross-references ("p. 3", "p. 19", "pp. 36–37") are to typescript pages; typescript page m is printed page 273+m.
**Read.** Full text, pp. 274–313, from the `.txt`. Formulas were read from page renders (115–150 dpi) of pp. 276, 277, 283–290, 292, 305, 306 and footnote 15 on p. 312; formulas quoted from other pages are reconstructed from the text layer and marked (txt). The works it leans on were not read: [4] (the 450-page VINITI deposit of 1969, "On the Ultraintuitionistic Justification of the Zermelo–Fraenkel System, I"), [5] ("On the Main Problem in the Foundations of Mathematics", then to appear), [11] (Hannover 1979 abstract). The 1970 paper [3] was not read for this note.

## What it says

### Structure

| pages | part | content |
|---|---|---|
| 274–283 | Part I, §§ 1–6 | summary of the programme; proofs as "regular systems of texts" with the Carnap rule; arrows; rules; C-cycles; "semi-proofs" |
| 283–302 | Part II, §§ 1–15 | the model with processes D^j; "predicative" lengths; degree, weights, ranges; the weight-arrow condition; fragments with finite models; the r.s.t. for a formal proof; weight superscripts; axioms (Res), (Ext) |
| 303–309 | Part III, §§ 1–3 | what a finitized proof still lacks; "justification" of (Ext); a border of satisfaction; the one-sorted case and NF |
| 309–310 | Appendix | how the demonstroids of [4, pp. 194–237] are to be amended |
| 311–313 | Footnotes {1}–{22}, Bibliography [1]–[11] | |

The paper states no theorem. Its claims are: a finite model for each formal proof in certain fragments of a ZF-like system ("consistency half-proof"), and a sketch of how the missing logical axioms might be justified.

### Vocabulary: what is and is not defined here

Not defined in this paper, only named: "natural number series (Nn)" (p. 274; p. 283: "several Nn's - 'natural number series' - or connected processes"); the "prototheories" ("dealing with modalities, tenses, voices, rules of indentifications and discernings, semiotical principles of using signs, notions of 'relevancy', as well as of mentionings and uses", p. 274); the "reasoning theory"; the "ontological theory" ("developed, essentially as a branch of the modality theory, in order to recreate without circularities large natural numbers fitting the usual demands of a theory of algorithms", p. 274); "collations" (p. 281, footnote {12}). The words "feasible", "Zenonian", "tactic" do not occur. No heartbeats, no 10^12.

Defined here:

- deductoid, demonstroid (p. 274): "'deductions' and 'proofs' in the traditional sense are referred to as 'deductoids' and 'demonstroids' (or as 'formal' deductions and proofs)".
- termoid (footnote {4}, p. 311): "These are terms in the traditional sense, while the word 'term' is reserved for interpreted termoids."
- r.s.t. (p. 276): "Instead of a single deductoid D - say a demonstroid of a contradiction or a formal deduction from some hypotheses HS - a 'regular system of texts' (r.s.t.) shall be used which consists of the 'main' member (the deductoid with the needed sentence at its root) and further members h-subordinated to the 'main' member (h = 1, 2,...) and also being deductoids".
- arrow, absorbed/swallowed arrow, covering rule, composition of arrows, C-cycle, dangerous C-cycle, C-string, degree f, layer h(m), weight, range, normal assignment, weight-arrow condition, depth, EDP, BSR, predicative number, semi-consistent. Quoted below.

### Part I: the programme as he now states it

p. 274: "Among the 'traditional' assumptions which have been criticized and rejected as such in the new program are the assumptions of the uniqueness of 'the' (intuitive) natural number series (Nn), the soundness of 'mathematical induction', the objective nature (or clarity) of the notions of identity and distinction, and, finally, the assumption of the sufficiency of a language free from a formalized use of modalities, tenses, and other grammatical categories."

p. 274, the claim: "A model for an 'arbitrarily long' (in the new sense) fragment of a formal system Z̃F_k has been established and found sufficient for a consistency proof (in the revised sense) of that system. The system Z̃F_k is equiconsistent (in the usual sense) with the Zermelo-Fraenkel axiom system with k inaccessibles (ZF_k). (The number k was restricted in [4] to be 'finite' in the sense of the ontological theory but now this restriction can be dropped or considerably relaxed)."

pp. 274–275, on Gödel's second theorem: "Again in the sense of the ontological theory, 'finiteness' is imposed on the formal proofs in Z̃F_k - so that this consistency proof is not expected to conflict with the second Gödel Theorem because the 'finiteness' in the new sense is not expressed by a traditional formula. The use of the well-known Tarski argument by means of which the consistency of ZF_k is provable in ZF_{k+1} suffices for a relaxation of that restriction on lengths of formal proofs; the formal proofs may have any lengths available in the traditional metatheories provided that their 'existence' has a formal proof of length 'finite' in the sense of the ontological theory."

p. 275: "The proofs (in this program) are essentially of a definitional nature. [...] Thus 'proofs' in this program must be tautological (in a sense much more straightforward than the conventional use of the word 'tautology' for propositional axioms)."

p. 275, the change of approach: "In order to restrict some doubts of this nature, I have, starting in 1973-75, changed the original approach [3,4] to the study of the 'convincingness' of a deductoid and replaced it by a new approach which can be considered as 'finitistic' in a sense close to that once specified by J. Herbrand but now additionally specified in accordance with the prototheories."

p. 275, the ω-rule: "'Mathematical induction' (from n to n + 1) is dispensed with in the demonstroids and instead the Carnap rule (Ca) (of 'infinite induction' {footnote 3}) is used. Of course, this (apparently) clashes with the general finitistic trend of this program. It is important to stress that the applications of that rule - to be referred to as Ca's - must always be presented by a text (the Ca's presentation) which is a finite object and which yields the demonstroids [...] for the Ca premises." The premises' deductoids are not parts of the tree; they are the subordinated members (p. 276). "For the consistency proof it will suffice to consider the r.s.t.'s in which the numbers h are restricted by a fixed number (which may depend on the 'complexity' of the formulas in the 'main' member). This is one of the reasons why the proof can be finitized." (p. 276)

p. 276 (page render), substitution is recorded by an arrow in front of the formula; the "strong Bernays axioms" are

> x̄ → t ⊢ ∀. (∀x̄ A(x̄) ⊃ A(t))
> x̄ → t ⊢ ∀. (A(t) ⊃ ∃x̄ A(x̄))

"where the variable x̄ does not occur in t, and the termoid t, if it contains variables, contains at most one occurrence of function symbols." (∀. is the universal closure string.)

pp. 276–277, the further requirements (b)–(d): identifications of terms must be "timely", and "any two objects may be identified only when they are arrived in the process (or activity) of obtaining them" (p. 277); subordinated members arrive only after the member they are subordinated to; "(d) All relevant appearances of the (usual) logical postulates must be justified in full agreement with these tasks."

p. 277 (page render), the Carnap rule with arrows:

> ... x̄ →^s x, Γ^t(x), Δ^u ⊢ A(x) ... / Γ(x̄), Δ ⊢ ∀x̄ A(x̄)

x a value of the induction variable x̄; the arrows x̄ → x, Γ(x), Δ occur ≤ s, t, u times in the x-premise; arrows Γ(x̄) "absorb" the arrows Γ(x); the arrows x̄ → x are "swallowed". "(Ca) is an 'unusual' rule in that its premises, though 'presented', are not supposed 'present' in each application."

p. 278 (txt, forms confirmed by the restatement on p. 291): modus ponens accumulates arrows,

> (MP) Γ ⊢ A; Δ ⊢ A ⊃ B / Γ, Δ ⊢ B

and arrows are discharged only at the root of the main member by (M̄P): from Γ ⊢ F with all arrows of Γ accepted, F; "its rationale consists in that arrows must be preserved 'till the very end' for purposes of the analysis of their use". Conjunction rule (cr): Γ_1 ⊢ A_1 ... Γ_m ⊢ A_m / Γ_1, ..., Γ_m ⊢ &(A_1, ..., A_m), "No identifications or discernings of parts of two different premises are allowed above or below the bar."

p. 279: covering rules replace constant arrows by stronger ones, e.g. m → p by m → n when p ≤ n, m → n·q by m → n², m → q², "(That is a requirement imposed on the ranges: they shall always contain, together with an event e of a process - such as a Nn - any event d that arrives in the process earlier than e.)"

p. 280, composition: if a formula is preceded by x̄ → t(ȳ) and ȳ → s and this ȳ is identified, the composed arrow x̄ → t(s) must also be formed, and so on until every compositional identification is used. "the 'closedness property' expressed by an arrow x̄ → φ(ȳ) consists in that, for any value y of ȳ, φ(y) shall be a value of this x̄. [...] I wish to stress that the 'closedness' in this sense does not entail that φ(φ(ȳ)) shall be a value of x̄ - and, perhaps, the term 'semi-closedness' is preferable." "No rule shall entitle one to drop repetitions of arrows" (p. 280).

pp. 281–282: "For each r.s.t. member, R, it suffices to consider each range as containing its 'initial events' [...], closed with respect to functions which occur in this member - including those in the compositions - and, in addition, being an extension of or coinciding with each range of the variables of the same sort which occur in the r.s.t. members Q to which R is h-subordinated for some h > 0 - but not w.r.t. superpositions or iterations of these functions {Footnote 8}. [...] The infinite processes may thus be reduced to finite sets - which are not, however, to be accomplished at the moment of their consideration. That is the second reason why the consistency proof can be finitized."

p. 282, C-cycles: "A text of arrows x̄¹ → t¹(x̄²), x̄² → t²(x̄³), ..., x̄^m → t^m(x̄¹), where each t^i, if present, is a function symbol, i = 1, ..., m, is called a 'C-cycle' [...]. This C-cycle is called dangerous if at least one t^i is a function symbol."

p. 282, two senses of "fragment" of a ZF-like system: "(a) for any number ℓ (finite in the revised sense) all formal proofs of length ≤ ℓ form a fragment of the system, (b) some restrictions are imposed on the use of the logical postulates (actually only on the use of variables in them)."

pp. 282–283, status of a finite model: "The establishing of a finite model actually makes up only a part of a consistency proof, not sufficient for such a proof as a whole. In view of the Ultra-intuitionistic criticism, the 'existence' of a finitistic model does not grant the consistency of the respective fragments (in both senses (a) and (b)) unless a further analysis establishes the fulfilment of all requirements of the prototheories - see especially (b)-(d) on pp. 3-4. I don't exclude automatically a possibility of a finitistic model for a contradictory fragment. Because of that, I refer to the constructions of the finitistic models without such an accompanying analysis only as 'semi-proofs of consistency' or the like."

p. 283: "A formal system can be called 'semi-consistent' if any of its finite fragments is (say, if all of its theorems provable in ≤ n steps is semi-consistent for any n). The semi-consistency does not necessarily imply the consistency of the system; if the former is expressible by a Gödel style formula, then this formula may not imply (in the system) the consistency formula."

### Part II: the model

p. 283 (page render): "These processes, D^j, make natural models for ZF set theory without the infinity axiom. Instead, D^j has some number z_j + 1 of 'zeros' - a^j_0, ..., a^j_{z_j} - and two 'leading operations': [x_j] (which can be interpreted as the 'unit set' with x_j as its only member) and the 'unions' ⋃(𝔷¹_j, ..., 𝔷^m_j) (m ≥ 1) of the 'kernels' 𝔷^c_j, c = 1, ..., m, which are the zeros of D^j or have the shape [x_j]." Two unions are identifiable iff their kernel sets are; ⋃(𝔷) is identifiable with 𝔷.

pp. 283–284 (page render): j runs over 0, ..., k, "where k is any obtained number. Also a Nn, D^{−1}, shall be fixed; the number z_0 shall be considered as exceeding all D^{−1} numbers. There will be other Nn's, N_j, fixed so that z_0 belongs to N_0 and each N_j, 0 ≤ j < k, shall be 'shorter' than some number ż_{j+1}; z_{j+1} shall be defined as 2ż_{j+1} and considered as a N_{j+1}-number. The leading operations of D^j shall be considered as applicable any N_j-number of times." (The typescript has "2ż_{j+1}" on the baseline; whether the product or the power 2^ż is meant cannot be decided from the page. The uses that follow need only z_{j+1} ≥ z_j + ν(x_j) for all x_j.)

p. 284: N_j is closed under what is needed to enumerate D^j one-to-one by N_j-numbers ν(x_j) < ż_{j+1}; the events x_j get N_{j+1}-numbers ν^{j+1}(x_j) = z_j + ν(x_j); "The zero a^f_{ν^f(x_i)} is taken as the unit set with x_i as its only member, f = i + 1, i + 2, ..., k, and i = 0, ..., k − 1." The D^{−1}-numbers are α_1 (its zero), α_2, ..., with successor p; "For any D^{−1} number α_i and j = 0, ..., k the zero a^j_i of D^j shall be taken to be the unit set having α_i as its only member." Membership across sorts holds only by these stipulations; x_i = y_j is false for i ≠ j.

p. 284: this is "a kind of model for a version Z̃F_k of the system ZF for the set theory with an infinite set of 'individuals' ('Urelemente') and at least k inaccessible alephs; the extensionality, Fundierung, and choice axioms are not included in Z̃F_k. The objects of the universe for Z̃F_k are of k + 2 'kinds' or 'sorts' j = −1, 0, ..., k". A function q(x_j) with axioms [x_j ⊆ q(x_j)] and [x_j ⊆ y_j & y_j ⊆ x_j ⊃ q(x_j) = q(y_j)] is postulated "for the relative consistency proof of the extensionality axiom" (pp. 284–285); this is C6 of the 1960 paper.

p. 285 (page render): "The infinity axiom (in the Dedekindian form) is implied by two 'small Peano axioms' for D^{−1} and the axiom ∀α(α ε ⋃(a⁰_0, ..., a⁰_{z_0})) included in Z̃F_k [...]. The 1-1 mapping of ⋃(a⁰_0, ..., a⁰_{z_0}) into itself is achieved by the successor function p of D^{−1}". For j = 1, ..., k the event ⋃(a^j_0, ..., a^j_{z_j}) is the universe of Z̃F_{j−1}, whose ordinals "make an inaccessible aleph, On_{j−1}". "The logic of Z̃F_k is the k + 2 sorted (classical) predicate calculus (with equality and these 'disjoint' sorts or kinds)".

p. 285: "Surely this model is highly problematic from the traditional viewpoint because of the use of different Nn's N_j, j = −1, 0, ..., k. But the possibility of such Nn's - hinted at by the well-known 'non-standard models' (as well as by some intuitive examples [2]) - never was excluded by purely logical means. In another place I have shown that it can be supported by special research of a model-theoretical and semiotical nature [3-5]." ([2] is the 1961 paper; the "intuitive examples" are its heartbeats.)

### Which proof lengths are covered

p. 285 (page render): "The consistency proof for Z̃F_k deals only with formal proofs in Z̃F_k having 'length' {Footnote 9} among numbers which admit a construction of a sort which has been described in [5]. There I developed such constructions; in any case, n being constructed, 2^n becomes constructible and thereafter the modality theory entitles one to consider 2^n as constructed and thus a number 'available' for use in the quality of this n; thus the constructions may be repeated 2^n times with larger and larger numbers becoming available. A number m becomes 'constructible' as soon as a larger number does, and a small number - like 2 or 10 - is considered as constructed ab initio. Thus some 'predicative' numbers arise independently of any axiomatic system and any use of variables ranging over 'all' these numbers. Only these numbers will be used for 'length of proofs' in the consistency problem. That is, a number m is (called) 'predicative' if it is obtainable by some constructions introduced without any reference to m, or to a greater number, or to 'numbers' in general, so that these constructions produce m from numbers already obtained; any g-fold superposition of such constructions is considered as a construction available only if g is obtained." p. 286: "(This notion seems non-expressible in the traditional formal languages.)"

Footnote {9} (p. 311): "The 'length' of a proof can be measured differently; in particular - by the maximal 'complexity' - or 'degree', see p. 13 of a termoid in a compositional arrow." No measure is fixed.

p. 286 (page render): "Such a number ℓ being fixed, and there being an alleged contradiction proof Ctd_ℓ of length ≤ ℓ in Z̃F_k, only finitly many N_j-numbers become of relevance to Ctd_ℓ, so that the rest of the N_j-numbers can be disregarded in the study of Ctd_ℓ. Their 'existence' will not be used in the study of Ctd_ℓ, the number z_{j+1} exceeding the 'non-alien' (to the study) N_j-numbers becomes actually available. To be sure, the Nn's N_j (for j = −1, N_j is D^{−1}) must be supposed 'closed' w.r.t. a unary strictly monotone function s(ℓ); actually the addition of 2^ℓ and even of 2ℓ (or of 2^{2ℓ}) suffices (if ℓ ≥ 8). Thus the Nn's N_j become replaceable by finite 'segments' of numbers." (Superscripts are typewritten; "2^ℓ", "2ℓ", "2^{2ℓ}" is how the line reads on the page, and the order "2^ℓ and even 2ℓ (or 2^{2ℓ})" is as printed.)

### Degree, weights, ranges

p. 286 (page render): the degree or type of x_j: f(a^j_h) = 0; f([x_j]) = f(x_j) + 1; f(⋃(𝔷¹_j, ..., 𝔷^m_j)) = max(f(𝔷¹_j), ..., f(𝔷^m_j)). The m-th layer h(m) = ⋃{𝔷_j | f(𝔷_j) ≤ m + 1}; hf(x_j) = h(f(x_j)); q(x_j) is taken to be hf(x_j);

> (0) f(hf(x_j)) = f(x_j) + 1.

For j = −1, f(α) is p(α).

p. 287 (page render): function symbols are chosen so that for t_j = φ(u_j)

> (*) f(t_j) ≤ f(u_j) + 1 (j = −1, 0, ..., k).

The logical postulates other than the strong Bernays axioms are the "Weak Predicate Calculus" (WPC). Non-logical axioms carry arrows, e.g. power set (p. 287): y_j → hf(x_j), t_j → z_j ⊢ ∀x_j ∃y_j ∀z_j (∀t_j(t_j ε z_j ⊃ t_j ε x_j) ⊃ z_j ε y_j); separation: y_j → x_j ⊢ ∀. ∀x_j ∃y_j ∀z̃(z̃ ε y_j ~ z̃ ε x_j & φ(z̃)); union (p. 288): y_j → hf(x_j) ⊢ ...; replacement (p. 288): u_j →² z_j, y_j → hf(z_j) ⊢ ...; infinity (p. 289): y_0 → I⁰ ⊢ ∃y_0 ∀α(α ε y_0) and y_j → I^j ⊢ ∃y_j &_{h=−1}^{j−1} ∀x_h(x_h ε y_j), with I^j = ⋃(a^j_0, ..., a^j_{z_j}), f(I^j) = 0.

pp. 287–288 (page render): "Let De be any formal proof or deduction in Z̃F_k (in particular, it may be Ctd_ℓ discussed earlier). For any j = −1, 0, ..., k, let m_j be a N_j-number such that f(t_j) ≤ m_j for any constant termoid which occurs in De. Let there be an assignment Asm of N_j-numbers wx̄_j to all variables x̄_j which occur in De. I shall call wx̄_j the 'weight' of x̄_j (under Asm). Let the 'range' rg x̄_j be defined, for each variable x̄_j in De, as the set {x_j | f(x_j) ≤ m_j + wx̄_j} of all events of D^j which fit the condition f(x_j) ≤ m_j + wx̄_j. Only those events of D^j shall be considered as 'non-alien' to De [...] which belong to rg x̄_j for some x̄_j in De."

p. 288: "Asm will be called a 'normal' assignment if, under Asm, any arrow ȳ_j → φ(x̄_j) [...] which precedes an axiom in De is 'correct', i.e. each value of its right side has to be a value of its left side."

p. 289: for union, power set, separation and pair the correctness of the arrows is checked "in the usual way in accordance with type theory". "Here I drop this checking for the Replacement axioms (which are beyond the type theory)". The demonstroids of [4] for the axioms of Z̃F^i_k "also apply to the stronger system Z̃F_k and yield just the arrows above for the axioms. That suffices also for the purpose of this checking."

p. 290 (page render): "The logical axioms of the WPC are satisfied under any assignment Asm because they are expected to hold for arbtrarly chosen finite ranges of their variables {Footnote 11}. In order, therefore, to satisfy all logical axioms of De, it suffices to satisfy the strong Bernays axioms i.e. to make their arrows ȳ_j → φ(x̄_j) correct." By (0) and (*) it suffices that the "weight-arrow condition" (w.a.c.) holds:

> (a) wx̄_j < wȳ_j

and, if φ is void (the arrow is ȳ_j → x̄_j),

> (b) wx̄_j ≤ wȳ_j.

"Now in order to get a finite model for De, it suffices to find such an assignment Asm that the w.a.c. (a) (or, respectively, (b)) is satisfied by all arrows in De."

The model is therefore not one structure with one domain per sort. Each variable occurrence has its own finite range {f ≤ m_j + w}, a successor-like function maps the range of a variable of weight w into the range of a variable of weight w+1, and the infinity axiom is satisfied because the injection p leaves each range for the next one.

### The obstacle and the fragments

p. 290: (a) cannot be satisfied if the arrows of De contain a C-cycle with at least one function symbol ("dangerous"); with none, weights are assigned along maximal C-strings right to left, "the smallest weight compatible with the w.a.c." (p. 291).

p. 291: "Let us consider the fragment of Z̃F_k consisting of the formal proofs without dangerous C-cycle; call it Z̃F_k^{wdc}." Whether Γ ⊢ F contains a dangerous C-cycle is decidable, and the proof predicate B^{wdc}(m, n) stays primitive recursive.

p. 292 (page render): "This restriction, i.e. not containing dangerous C-cycles, intrudes if one is trying to prove in Z̃F_{k+1} the consistency formula Con_{Z̃F_k} for Z̃F_k (due to Tarski). I am unaware of another example in Z̃F_k. Also, some paradoxes in the extended language (see [4, part VI]) are prevented just by dangerous C-cycles {Footnote 15}. One of these paradoxes consists in the possibility of establishing not only the infinity but also the finiteness of I^j (j = 0, ..., k). If the 'Tarski argument' were formalizable without any dangerous C-cycle (and so far no theorem convincingly prevents that), then a simple finite model for a version of this paradox seems almost unavoidable." Footnote {15} (p. 312, page render): "Therefore, there is an example of a formula A & ¬A^c formally provable in Z̃F_k^{wdc} where A^c is congruent to A."

p. 292: modus ponens can create a dangerous C-cycle, because each renaming of a bound variable is a strong Bernays axiom with arrow x̄ → ȳ. For sorts j ≥ 0 a type-theoretic formalization prevents dangerous cycles; "But this argument does not apply to the case of j = −1. However, the derivation of the Dedekindean infinity axiom can be performed without any dangerous C-cycle."

pp. 292–293: any finite list of primitive recursive function symbols may be added, majorized by a strictly monotone unary φ(α) > α, with rg ᾱ = {α | α < φ^{wᾱ}(m_{−1} + wᾱ)} (txt), the superscript being wᾱ-fold iteration. "Thus, primitive recursive function theory can be imbedded in Z̃F_k^{wdc}. This theory is 'sufficiently non-circular' that it can be developed without dangerous C-cycle. In particular, both Gödel incompletness theorems can be proved for Z̃F_k^{wdc} (not withstanding the possibility of a finite model)." (p. 293)

p. 293: a narrower fragment with a canonical assignment. "For any part A of a formula F, let its 'depth', dA, be defined as the number of free variables in A. [...] Now the idea is to define wx̄ as the depth of the quantifier occurrence of x̄." A formula has the "equal depth property" (EDP) if all quantifiers Qx̄ with the same x̄ in De have the same depth. p. 294: in the distributivity axiom (Dis) ∀.∀x̄(B ⊃ C) ⊃ (∀x̄B ⊃ ∀x̄C) the three ∀x̄ may have different depths; "This case can prevented by imposing the restriction that ∀x̄B, ∀x̄C contain the same free variables. I call that the 'both sides restriction' (BSR)". The resulting fragment is Z̃F_k^{BSR}; with further EDP formulas postulated as needed it is Z̃F_k^{ed} ⊆ Z̃F_k^{wdc} (p. 295). "That is, however, not a full logic." (p. 295) The Gödel theorems are still provable for Z̃F_k^{ed} (p. 295).

p. 296: Z̃F_k is replaced by its intuitionistic version Z̃F^i_k (∃, ∨ by ¬∀¬, ¬&¬; instances of ¬¬P ⊃ P for atomic P = x_i ε y_j postulated), equiconsistent by the translation of Kleene § 81. The formal system of the r.s.t. is S′, its metatheory S* (pp. 296–297). Three kinds of Carnap rule are allowed in S* (p. 297): "parametrical", "recursive" (rCa, the case of usual induction, with a base schema and an inductive-step schema), "simple" (SCa, premises obtained from atomic axioms by propositional steps). An r.s.t. using only these is "normal"; a normal r.s.t. is determined by its main member and the assignment of ranges, and its height (the maximal h of an h-subordinated member) is determined by its presentation (p. 299).

p. 298: weights in subordinated members: a quantifier occurrence of depth d in a member h-subordinated to the main one gets weight h + d.

p. 300: from § 15 the weights are written as superscripts on variables, x_j^b, bounded by w_j for sort j. Axioms (txt, pp. 300–302): (Dis^{bc}) ∀.∀x̄^{max(b,c)}(B ⊃ C) ⊃ (∀x̄^b B ⊃ ∀x̄^c C); (Fi1), (Fi2) for fictitious quantifiers; (WBA) weak Bernays axioms; (SBA) x̄_j^c → t_j ⊢ ∀.(∀x̄_j^c A(x̄_j) ⊃ A(t_j)); equality-substitution (E-S) x̄_j^c → t_j ⊢ ∃x̄_j^c(x̄_j^c = t_j). With BSR only (Dis^{bb}) is available; "In order to regain the strength of the WPC, only two further axioms suffice, viz.:

> (Res) ∀x̄^c B ⊃ ∀x̄^b B,
> (Ext) ∀x̄^b B ⊃ ∀x̄^c B

where, in both cases, b < c." (p. 302)

(Res) holds in the finite model (smaller range). (Ext) says that what holds on the range of rank ≤ m_j + b holds on the range of rank ≤ m_j + c; it does not hold in the model.

### Part III: what is missing

p. 303: "For the purpose of the consistency proof for ZF_k, I used in [4] the model with (the) k + 2 infinite processes D^j, j = −1, ..., k. These processes were used as the ranges of the variables of different kinds. The problem of dangerous C-cycles did not arise - because they are 'dangerous' just for the finite assignment which was there not at issue. So, the deductoid used for the 'main' member of the r.s.t. might contain any C-cycles and there were no restriction on the quantification postulates. Other problems were important in view of the ultra-intuitionistic criticism - and the prototheories yielded solutions which in a sketchy form have been considered in [4]. Since then, they were given an essentially more constructive form and I intend to prepare that for publication."

p. 303: "In what follows, I shall consider the finiticized approach to the consistency proof. The deep problems raised by the ultra-intuitionistic criticism are not answered just by the finitization, even if the latter is completed. Actually - where is a proof that excludes the possibility that one day a paradox of the sort mentioned on p. 19 will be presented, without any dangerous C-cycle or even with the WPC restricted by B.S.R.? That is the reason why I avoid referring to these models as to the consistency proofs - even for the fragments of logic I have considered above, and instead use the term 'half-consistency proof' - or, even better, the consistency half-proof."

p. 303: "Now, in order to half-prove the consistency of [Z̃F_k], it remains to involve the axioms (Ext) in these half-proofs. For that end I have to change the interpretations of the non-fictitious quantifiers ∀x̄_j, ∃x̄_j whose variables occur in the variable arrows of the r.s.t." The interpretation (pp. 303–304): an occurrence of a closed ∀x̄_j A(x̄_j) at a member Q means its "provability" in the context Q, i.e. the fulfillability of a deductoidal r.s.t. R with that root, whose last step is a Ca belonging to a class K_Ca closed under what the given r.s.t. and the justifications of its logical axioms use. "All these Ca's possess the property of extendability - the 'ext-property' - consisting in that their induction variable x̄_j^b can be replaced by x̄_j^c (b < c ≤ w_j) throughout the conclusion sentence and also in arrows, if any." (p. 304) Hence ⊢ ∀x̄^b B gives ⊢ ∀x̄^c B, "and, by the tautological nature of the 'proofs', ⊢ ∀x̄^c B yields ∀x̄^c B".

p. 305 (page render): "That shall become, upon appropriate specifications, a method of justification of the axioms (Ext). {Footnote 22}. This method has to be compatible with the interpretations of ∀x̄'s in other logical postulates, including the rule (Ca). [...] The justifications have been considered for all logical axioms and their uses in the context of the r.s.t.'s at issue. However, they must still be considered with caution because the work was done in many stages; the assignments of ranges described above were found in 1979-80, after the Reasoning Theory was displayed - for purposes still connected with the use of different Nn's - in early 1977. Now, the whole work is to be put together in order to certify that the justifications are compatible with each other.

Too many technicalities are invloved to present a definite answer today. The justification of (Ext) - if acceptable in the context of the paradox mentioned on page 19 - shall also yield a finitized case of that paradox. Even though the explanation of [4, part VI] still applies, the question still arises about the whole work, viz.: is it a finitization of the theories dealing with infinity - or, is it rather an infinitization of a supposedly finite field?"

pp. 305–306: the paradox "arises because of the involvement of the identifications of a⁰_{ν⁰(α_h)} with a_h for instances of h not restricted to satisfy h < m_{−1}"; "The natural demand consists in that such identifications shall be performed explicitly, or by explicitly stated rules."

p. 306 (page render), the border of satisfaction: "outside the r.s.t. members the systems S′, S* with the axioms Ext, Res - or Dis^{bc} with any b, c ≤ w_j for the variables of the kind j - are not to be 'consistent with the model'. The numbers m_j, w_j determine a 'border of the satisfaction' for these axioms by the model." Example: the sentence ȳ_j^{w_j} → φ(x̄_j^{w_j −1}) ⊢ ∀x̄_j^{w_j −1} ∃ȳ_j^{w_j}(ȳ_j^{w_j} = φ(x̄_j^{w_j −1})) with the instance of (Ext) raising w_j − 1 to w_j yields by MP "the false sentence" with x̄_j^{w_j} in place of x̄_j^{w_j −1}. "But this sentence does not occur in the r.s.t. at issue (because in S′, S* these x̄_j, ȳ_j in the last formulas should have different depths)."

pp. 306–307: shift axioms Sp1, Sp2 (∀.F ⊃ F*, ∀.F* ⊃ F, F* = F with all weight superscripts raised by 1) and Sp1^d, Sp2^d can be made to hold by re-choosing the parameters: m*_j = m_j + d, w*_j = w_j + 2d, z*_{j+1} = δ(m*_j, w*_j), where "it is easy to present z_{j+1} as δ(m_j, w_j) where δ stands for a binary primitive recursive function" (p. 307, txt); the d needed is at most d̄ = "the maximal c − b or b − c in the Dis^{bc} to be justified times the maximal height of the construction tree of a formula in a r.s.t. member". The function δ is not written down.

pp. 307–309, the one-sorted case: drop the individuals, the raising function and D^{−1}, let k = 0. "In this way the model becomes just a banal model for the cumulative type theory" T^{cu}, with weight superscripts as type superscripts. Adding all closed F ≡ F* gives T^{cu}_{Sp}, into which Specker's extension T̂_{Sp} of simple type theory embeds; the axioms F ≡ F* "are provable in the model by means of the axioms (Ext)". "Thus, T^{cu}_{Sp}, and then T̂_{Sp} and then NF, can be semi-proved consistent {Footnote 20}." (p. 309) "However, by the earlier work by Specker [8], the infinity axiom is formally provable in NF which seems to bring a paradoxical situation in a quite finite domain again." (p. 309)

Appendix (pp. 309–310): the demonstroids for the non-logical axioms of ZF_k are in [4, part IV, pp. 194–237], in a form with arrows written separately, a many-valued symbol for "a member of x_j", auxiliary demonstroids and identificational arrows; instructions are given for covering those arrows. "The revised form of them is going to be prepared for publication in a forthcoming work." (p. 310)

### Gödel's second theorem and Kreisel

On Gödel the paper says three things, all quoted above: (1) the lengths of the proofs covered are "finite" in the sense of the ontological theory, and that notion "is not expressed by a traditional formula", so no conflict is expected (p. 274), the same for "predicative" numbers (p. 286); (2) semi-consistency, if expressible by a Gödel-style formula, need not imply the consistency formula in the system (p. 283); (3) both incompleteness theorems are provable for the fragments Z̃F_k^{wdc} and Z̃F_k^{ed} that have finite models for each proof (pp. 293, 295). There is no argument for (1) beyond the assertion.

Kreisel is not mentioned. His name does not occur in the text, the footnotes or the bibliography, and no criticism by anyone is answered.

### The ZF argument as sketched here, step by step

1. ZF_k (ZF with k inaccessibles) is equiconsistent with Z̃F_k: k+2 sorts, urelements, no extensionality, foundation or choice, with q(x_j). Asserted (p. 274); not shown.
2. Z̃F_k is equiconsistent with its intuitionistic version Z̃F^i_k with ¬¬-stable ε (p. 296, by Kleene § 81).
3. Formal proofs are r.s.t.'s: finite trees of sentences Γ ⊢ F with arrow texts Γ, the Carnap rule given by finite presentations, subordinated members of bounded height (pp. 275–282).
4. Only proofs whose length ℓ is a "predicative" number are considered (p. 285). Given an alleged contradiction Ctd_ℓ of length ≤ ℓ, the series N_j may be cut to finite segments closed under a function s(ℓ) (p. 286).
5. Intended model: processes D^{−1}, D^0, ..., D^k over series N_j of increasing length, z_0 beyond D^{−1}, z_{j+1} beyond N_j (pp. 283–285).
6. For the given proof De: bounds m_j on the degree of constant termoids, weights w for variables, ranges {f ≤ m_j + w}. If the weights satisfy the w.a.c. for every arrow of De, all axioms occurring in De hold in these finite ranges (pp. 287–290). The check for Replacement is dropped (p. 289) and referred to the demonstroids of [4], which are in another format (Appendix).
7. A weight assignment exists iff De has no dangerous C-cycle. So every proof in Z̃F_k^{wdc} (and in Z̃F_k^{BSR}, Z̃F_k^{ed}) has a finite model: these fragments are "semi-consistent" (pp. 290–295).
8. **Not carried out.** To cover the full logic one needs (Dis^{bc}) for b ≠ c, i.e. (Ext), which is false in the finite model beyond its "border of satisfaction". (Ext) is to be justified by reading ∀ as provability by an r.s.t. whose final Carnap rules have the ext-property. "Too many technicalities are invloved to present a definite answer today" (p. 305); the compatibility of this reading with the justifications of the other logical postulates is not certified.
9. **Not carried out.** Passing from a semi-proof to a proof requires the prototheoretic analysis of identifications, (b)–(d) of pp. 276–277. Not in this paper; said to be sketched in [4] and since put in "more constructive form", unpublished (p. 303).
10. **Not addressed.** Passing from "no contradiction of predicative length ℓ" to consistency: by the remark on p. 274–275, via the Tarski argument, any length is allowed whose existence has a formal proof of "finite" length. On p. 292 the same Tarski argument is the one known derivation that needs a dangerous C-cycle.

## Against 1961

- **Target.** 1961: ZF⁻_i + (A) (system S). 1981: Z̃F_k with k inaccessibles from the start, and no axiom (A); the consistency of intermediate cardinalities and the negation of choice are not mentioned.
- **Short series.** 1961: K = childhood heartbeats, explicitly shorter than 10^12, and K_l. 1981: an unspecified Nn D^{−1} with numbers α_1, α_2, ... and successor p, and a number z_0 "considered as exceeding all D^{−1} numbers". The notation survives: 1961 has events α_i of K_l with {α_i} = a_i; 1981 has "the zero a^j_i of D^j shall be taken to be the unit set having α_i as its only member".
- **Long series.** 1961: one N with 2^n total and iterable N times (postulate Trad), further N_1, N_2, ... only conjectured for inaccessibles. 1981: N_0, ..., N_k from the start, justified by the "ontological theory"; Trad is not named; lengths are "predicative" numbers closed under n ↦ 2^n iterated an obtained number of times.
- **Numerical link between proof length and model.** 1961: l = 2^(l_0+k), k ≤ 50, atoms a_0..a_{10^12·l}, lower bound log₂ l − 40. 1981: no closed formula. The link is: m_j = maximal degree of a constant termoid in the proof, w_j = maximal weight (depth of quantifier plus height of subordination), ranges of rank ≤ m_j + w, z_{j+1} = δ(m_j, w_j) for an unspecified primitive recursive δ, segments closed under adding 2^ℓ.
- **What counts as length.** 1961: number of formula occurrences. 1981: undetermined (footnote {9}); the quantities that drive the model are degree of termoids, depth (number of free variables) and height of the r.s.t.
- **Arrows.** Both have arrows from substitutions in Bernays axioms and their products. 1961: arrows "accompany" formulas, and a proof body has a soul if all termoids in iterated products are terms (conditions I–II). 1981: arrows are part of the sentence Γ ⊢ F, are accumulated by MP, never contracted, discharged only at the root; condition II becomes the weight-arrow condition and the absence of dangerous C-cycles, which is decidable.
- **Condition III (identifications bounded in K_l).** 1961 states it and admits a gap in verifying it. 1981 does not state it; it is the content of the unperformed step 9, and the paradox it was meant to block (I both infinite and finite; 1961's "contradiction apparente") is said to reappear in finitized form if (Ext) is justified (p. 305).
- **Modus ponens.** 1961 rejects "⊢A et ⊢A⊃B entraînent ⊢B" and has theories where A and ¬A are provable and A & ¬A is not. 1981 keeps this as footnote {15}: A & ¬A^c provable in Z̃F_k^{wdc} with A^c congruent to A; the conjunction rule forbids identifications across premises.
- **Model.** 1961: one model D_l, infinite as a process, in which all S-theorems with proofs of length ≤ l_0 are theorems of F(D_l, K_l). 1981: for each proof a finite family of ranges, one per variable occurrence, with (Ext) as the residue.
- **Fragment.** 1961: F(D_l, K_l) defined by restrictions A–H on arrows, later I–L. 1981: Z̃F_k^{wdc}, Z̃F_k^{BSR}, Z̃F_k^{ed} defined by restrictions on variables in logical axioms.
- **Induction.** Both replace induction by Carnap's rule; 1981 requires finite presentations of three listed kinds.
- **Realizability route** (1961 pp. 219–220: recursive functions over D_l and K_l, analogue of Nelson's theorem, a machine that must wait for its inputs): absent in 1981.
- **Postulates named.** 1961: Trad, N-réalisabilité, irréprochabilité. 1981: none named; the weight is on the prototheories and the ontological theory, which are cited, not stated.
- **Self-assessment.** 1961: a gap "que je comble plutôt par l'intuition", and the proofs definitive only after Trad is justified. 1981: "consistency half-proof"; a finite model for a contradictory fragment is not excluded; whole work not yet put together.
- **By-product.** 1981 adds NF "semi-proved consistent" (p. 309). Nothing of the kind in 1961.

## What is unclear or disputed

- The paper is a report on unpublished work. Every load-bearing component is elsewhere: the demonstroids of the axioms in [4] (VINITI deposit), the constructions of predicative numbers in [5], the Reasoning Theory (1977, no reference), the range assignments "found in 1979-80".
- Step 6 for Replacement is explicitly dropped. For Replacement the arrows are u_j →² z_j, y_j → hf(z_j) (p. 288), i.e. the image set is taken one layer above z_j; why the values of the functional relation φ have degree bounded by that of its arguments is exactly the point "beyond the type theory", and it is not argued.
- "z_{j+1} shall be defined as 2ż_{j+1}" (p. 284) and "the addition of 2^ℓ and even of 2ℓ (or of 2^{2ℓ})" (p. 286) are typewritten with ambiguous superscripts. No derivation of either bound is given.
- "Length" is not defined (footnote {9}). The fragment in sense (a) "all formal proofs of length ≤ ℓ" therefore has no fixed meaning; nothing in Part II depends on ℓ except through m_j and w_j.
- The finite-model statement of step 7 holds for a single proof De. It is not a model of the fragment: two proofs have different m_j, w and so different ranges. "Semi-consistency" of the fragment means each of its proofs has such a family of ranges.
- (Ext) is false in the finite ranges (p. 306, his own example). The proposed justification reads ∀ as "provable by an r.s.t. with extendable Carnap rules" for this axiom and as truth in the ranges for the others. The paper says the compatibility of the two readings is uncertified. This is the hole.
- The NF remark is a test the method fails or passes depending on (Ext): Specker's ambiguity axioms F ≡ F* are derived "by means of the axioms (Ext)" (p. 308), and NF proves infinity, so a finite-range semi-model of NF cannot be a model in the ordinary sense. He notes the "paradoxical situation" (p. 309) and leaves it.
- The claim on p. 274 that the Tarski argument relaxes the restriction on lengths is in tension with p. 292, where formalizing the Tarski argument without a dangerous C-cycle is said to make a finite model of the paradox "almost unavoidable".
- The equiconsistency of ZF_k with Z̃F_k (no extensionality, urelements, k+2 sorts) is asserted with a reference only to [4]; the 1960 paper § 4 has a sketch for the one-sorted case.
- Typographical: "the banishing of beliefs", "arbtrarly", "finitly", "invloved", "Fundierung" are as printed. The system name appears as Z̃F_k and, for the intuitionistic version, with a superscript i; the OCR cannot distinguish them.

## What a kernel that counts should take from it

- **Judgement.** `Γ ⊢ F` where Γ is a multiset of arrows `x → t` (x a bound-variable name, t a variable, a constant termoid, or one unary function symbol applied to a variable). Rules as on pp. 276–281: SBA introduces `x → t ⊢ ∀x A(x) ⊃ A(t)`; MP takes the multiset union of arrow texts; no contraction of arrows; composition `x → t(y), y → s ⇒ x → t(s)` is forced whenever y is identified; arrows are discharged only at the root. This is a cut that is not free: every instantiation leaves a residue that the final check must pay for.
- **The final check is a graph problem.** Build the graph on variables with an edge y ⇒ x for each arrow `y → φ(x)` (strict if φ is present, weak if not). A weight assignment satisfying (a) w(x) < w(y) on strict edges and (b) w(x) ≤ w(y) on weak edges exists iff no cycle contains a strict edge. Minimal weights are longest-strict-path lengths. Enter this as a decidable side condition `wdc(De)` and compute `w`.
- **Size measures to record per derivation**, since these and not step count determine the model: m_j = max degree f of constant termoids of sort j; w_j = max weight; depth of a quantifier = number of free variables of the formula it heads; height of the r.s.t. (nesting of Carnap-rule presentations). The canonical weight is height + depth (p. 298).
- **Bound to check.** For De with `wdc(De)`: every non-logical axiom instance in De (pair, union, power, separation with the arrows printed on pp. 287–289) is true when each quantifier of weight w ranges over the hereditarily finite sets of degree ≤ m + w over the atoms occurring. Degree is computed by f(atom) = 0, f([x]) = f(x)+1, f(⋃) = max; layer property (0) f(hf(x)) = f(x)+1. This is a finite computation for small m, w and should be run. Then try Replacement with arrows `u →² z, y → hf(z)` and record where it fails; the paper does not do this case.
- **Test case 1: infinity without a cycle.** Derive the Dedekind infinity axiom for I⁰ with successor p on sort −1 and exhibit the arrow text; the paper claims no dangerous C-cycle is needed (p. 292). The ranges for sort −1 are initial segments {α < φ^w(m_{−1} + w)}.
- **Test case 2: the paradox.** Derive "I⁰ is finite" (e.g. equinumerous with a numeral, or not Dedekind-infinite) in the same system and locate the dangerous C-cycle, or find a derivation without one. Footnote {15} says A & ¬A^c with A^c an alphabetic variant of A is derivable in the wdc fragment; reproduce that pair and confirm that identifying A with A^c introduces an arrow x → y closing a strict cycle.
- **Test case 3: (Ext) at the border.** With weights as superscripts, check (Res) ∀x^c B ⊃ ∀x^b B (b < c) true in the ranges, and reproduce the counterexample to (Ext) on p. 306: from `y^w → φ(x^{w−1}) ⊢ ∀x^{w−1} ∃y^w (y = φ(x))` and (Ext) one gets `∀x^w ∃y^w (y = φ(x))`, false when φ raises degree.
- **Test case 4.** Tarski's proof of Con(Z̃F_k) in Z̃F_{k+1} by a truth definition: extract its arrow text and confirm the dangerous C-cycle the paper says it has (p. 292). The same check applies to any proof by induction on a formula in which the induction variable is substituted into itself, `n → s(n)`.
- **What not to take.** The numbers: this paper gives no bound of the form "contradiction length ≥ g(size)". The 1961 figures (l = 2^(l_0+k), log₂ l − 40) have no counterpart here; the relation between proof and model is through degree and depth, and the function δ is not specified.
