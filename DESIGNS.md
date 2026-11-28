# DESIGNS

Five designs for a kernel that counts. They differ in what the judgement is, which is why they differ in everything
else. No winner is picked. Each is stated so that it can be shown wrong.

All five are measured against the same object: the theory T₁[θ] of `artifact/THEORY.md` (F(0), F closed under
successor, ¬F(θ)) and the refutations `artifact/feas.py` constructs. The reference numbers:

| refutation of ¬F(θ) | lines (DAG) | symbols, formulas in full | uses of F(x)→F(Sx) | largest term | normal |
|---|---|---|---|---|---|
| θ = S^1024 0, direct | 2052 | 1.6·10⁶ | 1024 | 1025 | yes |
| θ = 2^n, unfolded | 13·2^n + 7 | grows like n·2^n | 2^n | O(n²) | yes |
| θ = 2^1024, two cut levels | 124 | 2494 | 1 | 17 | no (16 detours) |
| θ = tower of height h | 57h − 26 | grows like 2^h | 1 | 3h + 1 | no |

A design has to say which row it forbids, which it charges for, and how much.

---

## 1. ZF_n: a byte budget on a DAG proof stream

Kreisel's object from his 1967 review: "Let ZF_n be obtained from ZF by suppressing all proofs in ZF of length > n (on
some given definition of: length)". The definition of length is the proof file.

**Judgement.** `T ⊢[N] A`: some proof stream of at most N bytes is accepted by the verifier with final statement A.
N is a numeral outside the object logic. Derived judgement: `Con_T[N]` := no stream of ≤ N bytes ends in ⊥.

**Derivation data structure.** A flat byte stream in the style of Metamath/MM0 proof files: a sequence of commands
(push hypothesis, apply rule k to the top j stack entries, save to heap slot, load from heap slot, define
abbreviation). Terms and formulas live in a heap of hash-consed nodes; a lemma is a heap slot and reusing it costs the
bytes of the reference. So proofs are DAGs, formulas are DAGs, and definitions are allowed.

**Size.** Bytes of the stream. Nothing else. This is Parikh's §1 measure and Pudlák's ("the length of the proof as a
string"), with a fixed binary encoding in place of a symbol count.

**Checker cost.** One pass, O(N) time, O(N) heap, no recursion, no unifier: every rule application names its
instances. A verifier of this kind is a few hundred lines of C or Rust, or a first-order function one can admit and
reason about in ACL2. Identification of the cut formula is a pointer comparison.

**Can express.** Ordinary mathematics at ordinary speed: this is a normal proof checker with a length cap.
`Con_T[N]` is a Π₁ sentence about a concrete program and, by Pudlák 1986 Theorem 5.5, T itself proves it by a proof of
size polynomial in N for T = PA or ZF; Theorem 3.1 says not of size N^ε. So the family {Con_T[N]} is a ladder of true
statements each of which is checkable above its own budget and not below a root of it.

**Cannot express.** Feasibility of numbers. With DAG formulas a tower of height h is refuted in about 57h lines, so
T₁[2^1024] is inconsistent at a budget of a few kilobytes and T₁[θ] survives budget N only for θ a tower of height
on the order of N/57. This is Parikh's regime, exactly: "large numbers behave like infinite ones" means numbers that
are a tower in the budget.

**What would make it wrong.**
- If the intended claim is "2^1000 is not feasible", this design refutes the claim instead of supporting it.
- If the polynomial in Pudlák's upper bound for the concrete encoding has a small exponent c, then Con_T[N] has a
  T-proof of size N^c and the kernel at budget N^c certifies its own budget-N consistency: the hierarchy is as flat as
  it can be and the design says nothing new about foundations. Computing c for a concrete verifier is `QUESTIONS.md`
  Q9.
- Kreisel's objection in full: ZF_n is set-theoretically definable, so every fact about it is a fact of ordinary
  mathematics.

---

## 2. Normal derivations with a term-size index (Sazonov), as a Lean 4 deep embedding

**Judgement.** `Γ ⊢ⁿ[s] A`: there is a normal natural deduction of A from Γ in which every term occurrence has at
most s symbols. No bound on the number of lines.

**Derivation data structure.** Normality is made syntactic by splitting derivations into two mutually inductive
families, the intercalation form:

    inductive Neutral (Γ) : Formula → Type     -- hypotheses and axioms under E-rules only
      | hyp, ax, impE (major : Neutral (A ⟹ B)) (minor : Normal A), allE (major : Neutral (∀' A)) (t : Term)
    inductive Normal (Γ) : Formula → Type      -- I-rules, and a neutral at an atom or ⊥
      | impI, allI, ofNeutral, botC ...

A value of `Normal Γ A` cannot contain an I-rule conclusion as the major premise of an E-rule; there is nothing to
check. `termSize : Normal Γ A → Nat` is a structural fold taking the max over the `t` arguments and the terms of the
conclusion. Sazonov's NK′ (quantifiers split into weak, introduction-only, and strong, elimination-only) is the same
idea restricted to quantifiers and is a second inductive family to compare against.

**Size.** s = max symbols in a term. Length is recorded but not bounded.

**Checker cost.** Lean's kernel checks the embedding; a standalone checker for the same trees is linear in the tree.

**Can express.** Sazonov's FEAS once FEAS₀ is pinned down; M, S (middle, small numbers); Facts 4 and 5 as terms. And
the first theorem of the subject that a machine would have checked:

    theorem feas_metatheorem (d : Normal FEAS ⊥) : termSize d ≥ 2^1024

The proof is Herbrand's theorem for normal derivations from universal axioms (a normal derivation of ⊥ from ∀-axioms
is, after pushing ⊥_c up, a chain of instances) and `val t ≤ size t` for closed terms. The literal 2^1024 on the right
is a GMP numeral in Lean's kernel: the metatheory reaches the number the object theory denies. That is the regress
Sazonov names in his §3 and it is visible in the type.

**Cannot express.** Lemmas. A proved A ⇒ B cannot be applied to a proved A; A and ¬A can both be theorems
(A := ∀x(M(x) ⇒ M(x+1))) while ⊥ is not. A library in the usual sense does not exist; what exists is a library of
*derivation-producing functions* in the metalanguage, each call of which rebuilds the normal derivation
(`refute_unfolded` in the artifact is one: 13·2^n + 7 lines).

**What would make it wrong.**
- If the unproved half of Sazonov's claim (1), Γ ⊢⁰_f A ⇒ Γ ⊢ⁿ_f A, fails, NK′ and normality are different theories
  and the choice matters.
- If normal derivations of everyday statements have infeasible *length* (not term size), the design admits proofs
  nobody can write: the measure is the wrong one. Orevkov 1982 Theorem 1 is the warning: a formula with a 41k + 7 line
  proof with cut has no cut-free proof of height below 2·2_k + 1.
- If the liberalisation "cut formulas may contain only bounded quantifiers" (his §6) already allows a short proof of
  ¬Main Axiom-violating terms. Nobody has computed the bound for that system.
- Dean's objection: forbidding cut has no motivation outside the conclusion it is meant to protect.

---

## 3. Collation: occurrences, not formulas (Esenin-Volpin, after Geiser's reconstruction)

**Judgement.** `Γ ⊢ A ⋄ c`: a *demonstroid* (tree) ending in this occurrence of A, together with a collation
certificate c, is accepted. The rules that classically test two formulas for identity take a third premise:

    A      A′ ⊃ B      id(A, A′)
    ─────────────────────────────  (Geiser 1975, p. 97)
                 B

and `id(A, A′)` is itself derived, symbol by symbol, from identifications of the parts ("L'identification de deux
objets composés n'est possible qu'après celle de leurs parties composantes", 1961 p. 212). Transitivity and symmetry of
`id` are not rules; an identification that needs them must contain the steps.

**Derivation data structure.** A tree with no sharing: every formula occurrence is its own node, written out in full.
Each quantifier instance carries its *arrow* t → x. Each term occurrence carries a generation trace: the sequence of
constructor applications that produced it, each drawing a tick from a named counter (the "series" the term lives
in). A numeral S^n 0 is a *term* (as opposed to a termoid) only if its trace fits in the counter it draws from.
The soul of a derivation is the set of arrows closed under composition (t → x)∘(φ(x) → y) = φ(t) → y, with every
term in the closure traced (1961 condition II), plus the `id` subtrees (condition III).

**Size.** Total ticks: symbols written + symbols compared + terms generated in the arrow closure. In the artifact's
terms this is `symbols` + `collate` + the closure, with formulas in full.

**Checker cost.** Linear in the tree for I and III. Condition II is the cost centre: the closure under composition
of arrows is the set of terms that cut elimination would create, and can be non-elementary in the tree. The checker
computes it up to the budget and rejects on overflow; "has a soul within budget N" is decidable in time about N.

**Can express.** Esenin-Volpin's own system: two counters of different length (K short, N long), terms that fail to
denote, contradictions that are only "apparent" because the two A's of A & ¬A cannot be identified within budget. The
test targets are Geiser's three lemmas: (1) conditions C imply soul; (2) every ZF theorem with a proof of ≤ l lines has
a C-proof in S^l; (3) α = p(α) has no proof with soul.

**Cannot express.** Any theorem whose statement is large: without sharing, a formula of the tower refutation at
height 16 is 688 121 symbols. Reach under budget N is a tower of height about log₂ N, against N/57 for design 1.
Abbreviation, the ordinary tool of mathematics, has to be added back as a costed rule, and how to cost it is the
whole question.

**What would make it wrong.**
- If the arrow closure is always within a polynomial of the size of the normal form, then this is design 2 with
  different bookkeeping and the collation rule adds nothing. Testable on the artifact's derivations: compute the
  closure for the 124-line refutation and compare with 13·2^1024.
- If it is always within a polynomial of the *un-normalised* size, the design forbids nothing and is design 1 with
  trees.
- The conditions C that make Lemma 1 true were never published. A reconstruction that makes Lemmas 1–3 provable in
  PRA would confirm Kreisel's reading and refute the foundational claim; one that needs a reflection principle would
  locate the "something unstated".

---

## 4. Counting in the logic: bounded-exponential linear sequents

The short refutation works by using one hypothesis twice. In `refute_cuts`, Step_{k+1} is proved from an assumed
I_{k+1}(u) which is instantiated at y and again at y + 2^u. Carbone 2000 says the same thing in graph terms: a short
proof of F(big) must have a cycle in its logical flow graph, and cycles need cut together with contraction. So charge
for contraction instead of for cut.

**Judgement.** `Γ ⊢ A` in a linear sequent calculus with indexed exponentials `!ₚ A` ("A, at most p times") after
Girard–Scedrov–Scott's bounded linear logic, p a polynomial over resource variables. The feasibility axioms become

    F(0)        !ₚ (∀x. F(x) ⊸ F(Sx))        F(θ) ⊸ ⊥

and the budget is the index p in the *context*. The judgement `!ₙ Step, F(0) ⊢ F(S^n 0)` is derivable; the question
"how many successor steps does this proof use" is answered by its type.

**Derivation data structure.** Sequent derivations (or proof nets) with resource-polynomial annotations; the checker
does polynomial identity/inequality tests at each contraction, dereliction and promotion.

**Size.** Not a number attached from outside: the multiset of hypotheses with their multiplicities. Cut is a rule,
is free, and its elimination is polynomial in the resource polynomials, so no lemma can save more than a polynomial.

**Checker cost.** Linear in the derivation plus polynomial arithmetic at the exponential rules.

**Can express.** "F(θ) is reachable with p uses of Step" as a formula, compared across proofs. The relativised
predicate I₁(x) := ∀y (F(y) ⊸ F(y + 2^x)) can be defined, and Step₁ becomes I₁(u) ⊗ I₁(u) ⊸ I₁(Su): two copies in,
one out. n applications then need 2^n copies of I₁(0), i.e. 2^n uses of Step. The speed-up is not forbidden; it is
shown not to be a speed-up.

**Cannot express.** Classical arithmetic with unrestricted induction, or anything whose proofs contract freely. The
function space is linear; "for all x, P(x)" as a reusable lemma has to be `!ₚ` with a stated p. This is a logic for
the feasibility fragment, not a replacement kernel.

**What would make it wrong.**
- A derivation of `!ₚ Step, F(0) ⊢ F(θ)` with p polynomial in the *size of θ as a term* for θ = 2^n. That would mean
  some other trick than doubling a hypothesis shortens the chain. The lower bound "p ≥ val(θ)" for this calculus is a
  theorem to prove (it should follow from cut elimination plus the r = 0 case of Parikh), and until it is, the design
  rests on an analogy.
- If the polynomial index language is extended with 2^x (as in elementary linear logic) the bound is gone by design.
  The design is only as good as the index language is weak, and then the index language is where "feasible" was
  defined, by fiat.
- It may prove too little: if `!ₚ` bookkeeping makes Sazonov's Fact 4 unprovable, it is not a formalisation of his
  notion.

---

## 5. Pseudo-models: check the derivation against a finite structure

Kreisel and Ehrenfeucht's restatement of the 1961 argument: "given a derivation d, is there a mapping of the terms t in
d into hereditarily finite sets t̄, such that all formulas in d are true?" Make that the certificate.

**Judgement.** `d ⊨[M, v]`: d is a derivation in the ε-calculus form of the theory (quantifiers replaced by ε-terms,
so every line is a propositional combination of atomic formulas between ε-terms), M is a finite structure given
explicitly (for set theory: a finite set of hereditarily finite sets over atoms, as in D_l), v assigns an element of
M to every term occurring in d, and every line of d evaluates to true. A derivation of ⊥ has no certificate. The
budgeted statement is about *all* derivations: `∀ d, lines(d) ≤ l → ∃ M v, |M| ≤ g(l) ∧ d ⊨[M, v]`.

**Derivation data structure.** The ε-calculus derivation (lines are quantifier-free), a table of ε-terms, a table
of values. M for set theory is a list of HF sets by rank; membership and equality are computed.

**Size.** |M| (number of elements, or total symbols of their names), as a function g of the number of lines of d.
Esenin-Volpin's parameters are the conjecture g(l) = 10¹²·2^(l+50) atoms; Kreisel and Ehrenfeucht call 2^(l+50) "not
plausible".

**Checker cost.** Evaluating d in (M, v) is linear in d times the cost of ∈ on HF sets. *Finding* (M, v) is the
ε-substitution method: start with default values, repair the first false critical formula, repeat. For arithmetic
that terminates with a non-elementary bound; for set theory termination is equivalent to consistency. The kernel
only checks; the search is outside.

**Can express.** The 1961 model exactly: an infinity axiom satisfied by a set that is finite in M; the same term
getting different values in different derivations; "A and A → B hold but B does not, because B does not occur in d".
It is the only design in which the infinite sets of ZF are denoted by something.

**Cannot express.** Consequence. Truth in a pseudo-model is a property of one derivation; two certified derivations
do not combine unless their assignments agree, which is the collation problem of design 3 in semantic dress.

**What would make it wrong.**
- If g is non-elementary for derivations people write, certificates do not fit in memory and the design is a
  definition without instances. This can be measured: take real ZF derivations (a Metamath `set.mm` proof translated
  to ε-form), search for minimal (M, v), plot |M| against l.
- If g is tiny (pseudo-models of real derivations are small), the design is feasible and says something true about
  practice, and Kreisel–Ehrenfeucht's remark stands: the existence of the models was never the issue, the principles
  proving `∀ d …` are.
- Ville's observation gives existence from consistency. A proof of `∀ d …` for ZF in a weak theory is impossible by
  Gödel II; a design that claims one has smuggled in a reflection principle and should be able to say where.

---

## Across the designs

| | counted | cut | T₁[2^1024] at budget 10⁴ | where "feasible" is defined |
|---|---|---|---|---|
| 1 ZF_n | bytes of a DAG stream | free | inconsistent (124 lines) | nowhere; only proofs are bounded |
| 2 normal + term size | symbols of the largest term | absent | consistent (needs a term of 2^1024 symbols) | Main Axiom, in the object theory |
| 3 collation | symbols written, compared and generated | costs the size of the formula and of the arrow closure | open: depends on the closure | the counters terms draw from |
| 4 bounded exponentials | uses of each hypothesis | free, polynomially eliminable | consistent if the index language has no 2^x | the index language |
| 5 pseudo-models | size of a finite model of the derivation | irrelevant | no certificate for any refutation; the question is g(l) | the structure M |

Things every design must answer and none does yet:

- **Its own consistency statement.** For design 1 it is Con_T[N] and Pudlák's bounds apply. For 2–5, state the
  sentence, and say which of the Hilbert–Bernays–Löb conditions the budgeted provability predicate satisfies. Sazonov:
  "Gödel's argument … does not work for formalisms (like FEAS) without modus ponens rule." Nobody has checked what does
  happen.
- **Abbreviation.** Every design is decided by whether definitions of formulas are free (1), irrelevant (2, only terms
  count), forbidden (3), or typed (4). The artifact's tower rows are the test: 886 lines against 31 million symbols.
- **The trusted base counts too.** A Lean deep embedding is checked by a kernel with bignums and defeq; a statement
  "no derivation below N" proved there is proved by a proof whose own size is not bounded by N. Designs 2 and 4 as
  Lean embeddings inherit this; design 1 as a 300-line verifier can be read by a person, and that is its argument.
