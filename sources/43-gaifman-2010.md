# Gaifman 2010, "Vagueness, tolerance and contextual logic"

**Citation.** Haim Gaifman, "Vagueness, tolerance and contextual logic", *Synthese* 174 (2010) 5–46. DOI 10.1007/s11229-009-9683-9. Received 13 April 2009, published online 9 February 2010. Footnote 1 (p. 5–6): the work dates from 1996–2002 and was on the author's website from 2002; abstract in *Bull. Symbolic Logic* 7(3) (2001) 241.
**Text.** `/Users/ember/paperbin/gaifman2010-vagueness-tolerance-and-contextual-logic.pdf` (+ `.txt`). The text layer is the publisher's, not OCR. It is reliable for prose. It drops primes (`C′` prints as `C`), the turnstiles `⊢`/`⊨`, `Γ`, the box operator of Part II, and the labels (i′), (i″), (i‴), (1′). Pages 21, 25, 28, 29, 31 were rendered and read as images to fix those; the formulas below are from the images.
**Read.** Full text, pp. 5–46, including footnotes and references. Part II (§4, modal treatment of borderline cases, pp. 33–45) was read but is summarised in one paragraph, since it has no bearing on proof length.

## What it says

### Scope, and what the paper does not contain

The paper is about tolerant predicates of natural language ("walking distance", "noonish"). It does not mention Esenin-Volpin, Parikh, Sazonov, strict finitism, ultrafinitism, feasible numbers, or the length of proofs. Its word "feasible" is a property of a *context* (a finite set of objects): the context admits a classification that respects tolerance. It is not a property of numbers and it is not a bound on the number of inference steps. The idea "a proof that uses more than so many steps leaves the context" is not in the paper in that form. What the paper has instead is (a) a rejected "brute-force" restriction on derivations that bounds which *formulas* a derivation may use (pp. 16–17), and (b) the adopted notion of a feasible proof, which is a condition on each *line* separately (p. 32). Both are quoted below. The only reference to the strict-finitism literature is one sentence on Dummett (p. 9).

### Tolerance and the Sorites (§3.1)

p. 11: "Let us associate with the tolerant predicate P a nearness relation, N_P( , ), and express P's tolerance by

    (TC)  N_P(x, y) → (P(x) → P(y))

By a *Sorites conditional* I shall mean a conditional of the form P(a) → P(a′), where N_P(a, a′) holds".

p. 11: "Assume that the nearness relation is such that there are sequences, a_0, a_1, …, a_n, for which N_P(a_i, a_{i+1}) for all i < n, such that P(a_0) and ¬P(a_n) hold on any plausible account. The Sorites conditionals, P(a_i) → P(a_{i+1}), and P(a_0) imply, via n applications of modus ponens, the unacceptable conclusion P(a_n)." Variants: a single conjunction ⋀_{i<n}(P(a_i) → P(a_{i+1})), or ∀x[P(x) → P(x+δ)] with a_n = a_0 + n·δ. "Any acceptable analysis of the Sorites should handle equally well all these variants."

Thesis (pp. 11–12): the conditionals are "normative rules that are part of the meaning of the predicates in question. What is wrong in the Sorites reasoning are not the conditionals but the way in which they have been put together to produce the contradiction. The unsophisticated intuition that bans the stringing of 'too many' Sorites conditionals is essentially correct; the trick is to find a smooth, non ad-hoc way of building such constraints into the logic."

p. 16: "A rule that limits the use of another rule can itself be a meaning-determining rule." The analogy given is an instrument with a use limit and the theodolite: "Those who use theodolites avoid the adding up of too many measured angles, where 'too many' depends on the margin of error of each measurement and the desired accuracy of the total."

### The brute-force restriction (rejected, pp. 16–17)

This is the closest thing in the paper to a resource bound on derivations.

p. 16: "Now consider the restriction: a derivation should not use too many Sorites conditionals, where 'too many' means that the set of conditionals makes it possible to traverse a Sorites chain. Here, 'derivation' is defined in a standard way, using a standard system based on modus ponens and universal generalization; a wff is used in a derivation if it is either equal to, or a component of a wff occurring in the derivation. This restriction blocks all the versions of the Sorites paradox, including the version based on a universally quantified premise; that derivation is blocked, since it involves instantiations to all the conditionals of the chain."

p. 17: "We can tighten it further: A derivation should not contain the names of all objects that make a Sorites chain. Further technical details can be worked out. The set of theorems of the resulting system is not closed under modus ponens; e.g., we can prove P(a_0) → P(a_i), using the first half of the Sorites chain, and P(a_i) → P(a_n), using the second half, but we cannot prove P(a_0) → P(a_n). The system thus allows for some forgetfulness".

Reason for rejecting it (p. 17): "The brute force approach is unsatisfactory since it imposes a restriction on proofs, without making explicit the underlying contextual element of local usage."

Note what is counted: not steps and not symbols, but the *set of Sorites conditionals occurring as subformulas* (first version) or the *set of names occurring* (tightened version). The bound is "fewer than a full chain".

### Contexts, informally (§3.1 end, §3.2.2)

p. 17: "A context, in my proposed logical system, is a set consisting of objects that, on a single occasion, have to be classified with respect to the predicate. Tolerance is the requirement that near enough objects be classified alike. A context for which there exists a classification satisfying the requirement, as well as the semantic axioms governing the predicate, is called *feasible*. In all the standard examples of tolerant predicates, this is equivalent to the requirement that the context does not contain a Sorites chain."

p. 17: "ruling out non-feasible contexts leads to a cumbersome system. The better way is to allow all contexts but to restrict the tolerance requirement, so that tolerance is, by definition, tolerance in all feasible contexts. We shall see that also sentences and proofs have associated contexts. Those whose contexts are feasible form the feasible portion of the language; and it is within this portion that a tolerant predicate is meant to be used. The proof of the Sorites contradiction fails, because it requires an unfeasible context and in unfeasible contexts a tolerant predicate looses its tolerance: it has some sharp cutoff."

p. 20: "If P is a monadic tolerant predicate, then our contexts will be finite lists of objects that are to be classified as P's and non-P's." The relativised tolerance conditional:

    (TC*)  N_P(x, y) → [C](P(x) → P(y))

p. 21: from `N_P(x,y) → [C](P(x) → P(y))` and `N_P(y,z) → [C](P(y) → P(z))` one derives `N_P(x,y) ∧ N_P(y,z) → [C](P(x) → P(z))`. "This requires that the context in the two conditional be the same. Generally, if C is different from C′, we cannot derive something of this kind from" the pair with `[C]` and `[C′]`.

p. 21: "A context is *feasible* if its members can be partitioned into P's and non-P's without violating any instance of the tolerance conditional or any of the semantic axioms governing P (for example, a distance smaller than a walking distance should be a walking distance). The non-violation of the tolerance conditionals means that we do not introduce any sharp cutoff, that is, a cut between some a and b for which N_P(a, b) holds. This means that there should be at least one sufficiently large gap that can serve as a divisor between P's and non-P's. […] We can add a formula that expresses the statement that C is feasible as a conjunct to the antecedent of (TC*), this will give us the scheme: *C is feasible* ∧ N_P(x, y) → [C](P(x) → P(y))."

p. 21: "Tolerance is, by definition, tolerance in feasible contexts. An unfeasible context is one in which we would be forced to sharpen the predicate to a degree that makes it no longer tolerant. For example, we might be required, on the same occasion, to decide for each of the 2,640, distances d_n = n × 10′, n = 1, …, 2,640, which span the distance from 10′ to 5 miles, whether it is a walking distance […] context operators, [C], for unfeasible C's, are included in the language so as to round it off and avoid syntactic complications."

### TCL: syntax (§3.3, pp. 22–23)

p. 22: "**TCL** is first order logic, augmented by *context operators*, which are of the form [t_1, …, t_n], where t_1, …, t_n is any list (finite sequence) of terms […] Wffs are defined recursively, by the usual clauses and the following additional clause:
If t_1, …, t_n is a finite sequence of terms, and α is a wff, then [t_1, …, t_n]α is a wff. Occurrences of variables in the t_i's are free occurrences in [t_1, …, t_n]α."

p. 22: "We refer to t_1, …, t_n as a *context list*. The *context* corresponding to a list is the finite set consisting of the values of the terms."

p. 23: concatenation `C, C′`; "we include the empty list, where [ ]α is, by definition, α."

### TCL: semantics (§3.3.1, pp. 23–24)

p. 23: "A model for the language is a structure of the form (M, f), such that:
(1) M is a model for the context-independent vocabulary; the universe of M is denoted as |M|.
(2) f is a function such that f(X) ⊆ X, for every finite subset, X ⊆ |M|. The subset f(X) is supposed to consist of all members of X that, in the context X, fall under P. […]
We refer to f as a *context dependency function*, or for short: *cdf*."

p. 23: "For any cdf, f, and any context Y, let f^Y be the cdf that associates with every X the subset consisting of the members of X that fall under P, in the context X ∪ Y:

    f^Y(X) =_Df f(X ∪ Y) ∩ X.

[…] We refer to f^Y as the *conditionalization of f on Y*."

Truth clauses (pp. 23–24):
- context-independent atoms: as in M.
- "(M, f) ⊨ P(t) iff a ∈ f({a}), where a is the value of t." "This means that, by definition, P(t) is evaluated in the context consisting of t".
- "(M, f) ⊨ [t_1, …, t_n]α iff (M, f^Y) ⊨ α, where Y consists of the values of the t_i's."
- connectives and quantifiers: "The usual clauses of classical logic."

So `[C]P(t)` holds iff `a ∈ f(Y ∪ {a})`. There is no constraint on f at this stage (p. 24: "We have not imposed any restriction, in particular, nothing relating to tolerance").

### TCL: deductive system (§3.3.2, p. 24)

Base: any standard first-order system; "All first-order axiom schemes and inference rules are retained, where the wffs range over the language of **TCL**". With modus ponens and universal generalization as the rules, add the schemes:

    (I)   [x_1, …, x_n]α → [x′_1, …, x′_m]α,  where {x_1, …, x_n} = {x′_1, …, x′_m}
    (II)  (i)  P(x) ↔ [x]P(x)
          (ii) R(x_1, …, x_n) ↔ [y_1, …, y_m]R(x_1, …, x_n), for every context-independent R
    (III) [C][C′]α ↔ [C, C′]α
    (IV)  (i)  [C]¬α ↔ ¬[C]α
          (ii) [C](α → β) ↔ ([C]α → [C]β)
    (V)   [C]∀yα ↔ ∀y[C]α, where y does not occur in C

p. 25: "if α is any axiom of first-order logic then [C]α is a theorem, for every context C" (push C inward with (IV), (V)).

p. 25: "*Soundness and completeness theorem* If Γ is a set of sentences, then Γ ⊢ α ⇔ Γ ⊨ α." No proof is given, here or elsewhere in the paper.

Default scope (p. 25): "P(t_1) ∧ P(t_2) is equivalent to [t_1]P(t_1) ∧ [t_2]P(t_2), not to: [t_1, t_2](P(t_1) ∧ P(t_2))." The variant TCL* (p. 26) reads ∀xα as ∀x[t_1,…,t_n]α with the t_i the terms under P containing x free; it drops `∀x(α → β) → (∀xα → ∀xβ)`, changes instantiation to `∀xα(x) → [t_1,…,t_n]α(t)`, and "has a sound and complete deductive system" (asserted, not proved). Footnote 19: in TCL* "provably equivalent wffs, need not have provably equivalent generalizations".

p. 26, on quantifiers as conjunctions: the context-combining conjunction ∧# must not be used to read ∀, "because the ∧#-based interpretation combines all the contexts of the instances, resulting, as a rule, in an unfeasible context."

### Semantic constraints and the tolerance scheme (§3.4, pp. 27–30)

Semantic constraints on P are assumed to be finitely many universal sentences, combined as (p. 27)

    (1)  ∀u_1, …, u_k φ(u_1, …, u_k),   φ quantifier-free.

For "walking distance" with anti-monotonicity `∀x,y(x < y → (P(y) → P(x)))`, a clearly-P constant c and a clearly-not-P constant c′, the form imposed in all contexts is (p. 28):

    (i*)  ∀y_1,…,y_n ∀x,y [y_1,…,y_n][x,y] {(x < y → (P(y) → P(x))) ∧ P(c) ∧ ¬P(c′)},   n = 1, 2, …

p. 28: "The satisfaction of the scheme means that, for every context X, f(X) is an initial segment of X under the ordering <." General form:

    (1*)  ∀y_1,…,y_n ∀u_1,…,u_k [y_1,…,y_n][t_1,…,t_m] φ(u_1,…,u_k),   n = 1, 2, …

where t_1,…,t_m are the terms occurring in φ under P.

Feasibility, exactly, for the anti-monotone case (pp. 28–29): "For a context, X, let b_1 < ⋯ < b_j < ⋯ < b_{m−1} be all the members of X in ascending order, which are strictly between c and c′; let b_0 = c, b_m = c′. Then X is *feasible* iff, for some i < m, b_i and b_{i+1} do not stand in the N_P relation. For if b_i and b_{i+1} do not stand in the N_P-relation, we can define f(X) as the subset of X consisting of all members that are ≤ b_i; that is, we use the gap between b_i and b_{i+1} as a separator between P's and non-P's. […] Obviously, if the condition fails then there is no way of defining f(X) that does not violate tolerance." And: "if X is feasible, so is every X′ ⊆ X."

The tolerance scheme (p. 29): "the condition that characterizes the feasibility of a context of q members is easily expressible by a first-order wff in the context-independent vocabulary of **TCL**. Let *Fsble*(x_1, x_2, …, x_q) be this wff […] Tolerance is then expressible by the scheme:

    (TOL)  ∀x_1, x_2, …, x_q {Fsble(x_1, …, x_q) → [x_1, …, x_q](N_P(x_1, x_2) → (P(x_1) → P(x_2)))},   q = 1, 2, …"

General case (§3.4.1, pp. 29–30): a pair (X, X′) with X′ ⊆ X is a partial interpretation of P (true on X′, false on X − X′, undetermined off X); evaluate with Kleene's three-valued logic. "Define (X, X′) to be *compatible* with ∀u_1,…,u_k φ(u_1,…,u_k) if the value of this sentence under the partial interpretation of (X, X′) is not **f**." "A context X is feasible if there exists X′ ⊆ X for which the following holds: (X, X′) is compatible with ∀u_1,…,u_k φ and for all a, b ∈ X, if N_P(a, b), and if a ∈ X′, then b ∈ X′." For each q this is first-order expressible in the context-independent vocabulary. "It can be also shown that if a context X is feasible so is every sub-context" (not shown).

Size remark (p. 30): "any context that is not too large must be feasible, since it is bound to contain gaps. In the case of 'walking distance', even under a generous modulus of tolerance, by which the predicate is insensitive to a 200′ difference, we need at least 28 distances to span the interval from 300′ to 6000′; contexts of less than 28 distances are feasible. On the other hand feasible contexts can contain thousands of distances, provided that they have large enough gaps."

### Conservativeness (§3.4.2, pp. 30–31)

p. 30: "context change should have minimal effect. The cdf should not be capricious." The one precise instance given, for "walking distance" (p. 31):

    [x_1, …, x_n]P(x_1) ∧ y < x_1  →  ⋀_{i=1}^{n} { [y, x_1, …, x_n]P(x_i) ↔ [x_1, …, x_n]P(x_i) }

"Only the addition of members inside a separating gap may, sometimes, force changes."

### Feasible formulas and proofs; the theorems (§3.5, pp. 31–32)

p. 31: "Say that α *refers to the context X*, if, in the recursive evaluation that determines α's truth-value, the value of f for X is needed. This, it is easy to see, depends on M, but not on the particular f."

Syntactic computation (p. 31), "Correlate with every wff α a set, *cont*(α), of context lists":

    cont(P(t)) = {t}
    cont(α) = ∅, if α is atomic and its predicate is context-independent
    cont([C]α) = {C, C′ : C′ ∈ cont(α)}
    cont(α * β) = cont(α) ∪ cont(β), for every binary connective *
    cont(¬α) = cont(∀xα) = cont(∃xα) = cont(α)

(The third clause is printed as "cont([Cα])"; a typo.) p. 32: "a sentence α refers to the context X, iff X is the set of values (in |M|) of some context list, C ∈ cont(α), under some assignment of values to the variables occurring in C."

p. 32: "Call a sentence α *feasible* if it refers only to feasible contexts. Call a wff feasible if its universal generalization is a feasible sentence. Call a proof in **TCL** feasible if it consists of feasible wffs."

p. 32: "**The Completeness feasibility theorem** If Γ ⊨ β, where Γ is a set of feasible wffs and β is feasible, then there is a feasible proof of β from Γ."

p. 32: "There is a strengthening of the feasibility theorem by which all feasible consequences of (1*) can be derived from its feasible instances and the same holds for (TOL). This means that, as long as we are interested in feasible consequences, the additional axioms that characterize specific cases of tolerant predicates can be restricted to feasible sentences. We can therefore do all our reasoning within the feasible part of the system."

p. 32: "Say that two context lists are equivalent if the sets of terms occurring in them are the same. Call an *instantiation* of a context list any context list obtained by substituting variables by terms. **Localized completeness** If Γ ⊨ β, there is a proof of β from Γ consisting of wffs whose associated context lists are equivalent to instantiations of context lists associated with wffs of Γ or with β."

Proofs: none of the three statements, nor the strengthening, is proved or sketched. The paper says only that localized completeness "yields, as a corollary, the completeness feasibility theorem, and plays a part in proving the strengthened version". The corollary step is easy to supply: an instantiation of a context list takes, under any assignment, a set of values that the original list also takes under some assignment, so a line whose lists are instantiations of feasible lists is feasible. Localized completeness itself is a subformula-property-like statement for context lists and would need a cut-free or Henkin-style argument that the paper does not give.

§3.5.1 (pp. 32–33): adding variables X ranging over finite contexts, `[X]`, `x ∈ X` and a single wff `Fsble(X)` gives weak second-order expressive power and loses completeness; treating context variables schematically regains it.

### How the Sorites is blocked, line by line

The paper states the outcome (p. 17) but not the formal trace. From the definitions: the default-scope sentence `P(a_i) → P(a_{i+1})` is `[a_i]P(a_i) → [a_{i+1}]P(a_{i+1})`, which (TOL) does not give. (TOL) with q = 2 gives `[a_i, a_{i+1}](P(a_i) → P(a_{i+1}))`, i.e. by (IV) `[a_i, a_{i+1}]P(a_i) → [a_i, a_{i+1}]P(a_{i+1})`. The consequent has context {a_i, a_{i+1}}; the antecedent of the next conditional has context {a_{i+1}, a_{i+2}}. Modus ponens does not apply. To chain n steps all conditionals must sit under one `[C]` with C ⊇ {a_0, …, a_n}; that C is unfeasible, so the antecedent `Fsble(C)` of (TOL) is false and the instance is vacuous. The block is by context mismatch, not by counting steps. Each line of the attempted derivation is separately a feasible wff.

### (i) Formal system, (ii) objection, (iii) reply

(i) TCL as above: first-order language plus `[t_1,…,t_n]`; models (M, f) with f a cdf; axioms (I)–(V) over classical first-order logic; theory-specific schemes (1*), (TOL), conservativeness; defined notions cont(α), feasible wff, feasible proof. Variants TCL*, CSL# (fn. 18), TCLV (§4.3: a family (M, f_i)_{i∈I} with reflexive symmetric accessibility and a definiteness operator).

(ii) The paper makes no objection to strict finitism. It reports one (p. 9): "Dummett (1975) has argued that tolerant predicates infect natural language with inconsistency, implying that tolerance cannot be accommodated within a coherent semantics." As an argument: (P1) the use of P is governed by tolerance, N_P(x,y) → (P(x) → P(y)), for all x, y; (P2) there is a chain a_0, …, a_n with N_P(a_i, a_{i+1}), P(a_0), ¬P(a_n); (P3) the logic is closed under modus ponens without restriction; therefore the rules of use for P are inconsistent.

(iii) Gaifman's reply denies that (P1) and (P3) hold in the unrelativised form. Tolerance is the scheme (TOL), which holds only under `[C]` for feasible C; modus ponens is unrestricted but applies only to formulas whose context operators match. The theory (i*) + (TOL) is satisfiable (p. 29 gives f(X) on feasible X; on unfeasible X any initial segment containing c and not c′ will do), and the feasible fragment is deductively closed in the sense of the completeness feasibility theorem. Transposed to "F(x): x is feasible" with N_F(x, y) :⇔ y = x + 1, c = 0, c′ = θ: a context is feasible iff, together with 0 and θ, it omits at least one number strictly between 0 and θ.

Part II in one paragraph (pp. 33–45): borderline vagueness is treated separately with a definiteness operator read as "semantic necessity"; the logic argued for is KTB (reflexive symmetric accessibility), on the ground that in KTB a "standard scale" of iterated-modality degree sentences has margin of error one degree and a "one-refinement scale" two (theorem stated p. 40, no proof); S4 proves B^{2+n}ψ ↔ B^2ψ (p. 38, no proof). Nothing there concerns derivation size.

## What is unclear or disputed

1. No proofs. Soundness and completeness (p. 25), completeness for TCL* (p. 26), the completeness feasibility theorem, its strengthening, and localized completeness (p. 32) are all stated without proof and without a reference to where a proof is. The 2001 BSL abstract is cited for the "ideas" only. I did not look for an unpublished manuscript.

2. Feasibility of a wff is relative to M, but the theorems quantify over all models. "α refers to X" "depends on M, but not on the particular f" (p. 31), and whether X is feasible depends on N_P and < as interpreted in M. The completeness feasibility theorem says "Γ ⊨ β", which ranges over all (M, f). The statement makes sense only for a fixed M, or with "feasible" read as "feasible in every M satisfying the context-independent part of Γ". The paper does not say which.

3. Feasible proof is a per-line condition. "Call a proof in TCL feasible if it consists of feasible wffs" does not bound the union of the contexts of the lines, the number of lines, or the number of distinct terms in the proof. A feasible proof may mention, on different lines, every member of a Sorites chain. This differs from the brute-force restriction of pp. 16–17, which constrains the whole derivation. The paper presents the first as the principled form of the second but they are not equivalent: the brute-force system is "not closed under modus ponens" (p. 17), while feasible TCL proofs are closed under modus ponens whenever the conclusion is a feasible wff.

4. A sharp cutoff remains in singleton contexts. `P(t)` is by definition `[t]P(t)`, and f({a}) is defined for every a. With (i*), {a : a ∈ f({a})} is an initial segment containing c and not c′, so in an M where the order between c and c′ is discrete and well-founded (the integers from 0 to θ) there is a least a with ¬P(a), and `P(a−1) ∧ ¬P(a)` is true while `[a−1, a](P(a−1) ↔ P(a))` is also true. The paper concedes the general point ("in unfeasible contexts a tolerant predicate looses its tolerance: it has some sharp cutoff", p. 17; "the truth-value of P(c) (i.e., P(c) in the context {c}) can vary" between worlds, p. 45) but does not discuss that the unrelativised sentence `∀x(P(x) → P(x+1))` is false in every model of (i*) over such an M. A strict finitist who wants `∀x(F(x) → F(Sx))` as an axiom gets only `∀x[x, Sx](F(x) → F(Sx))`.

5. The conservativeness scheme (p. 31) has the antecedent `[x_1,…,x_n]P(x_1)`, so it constrains only additions below a member already classified P. It does not relate `[a, a+1]P(a+1)` to `[a+1]P(a+1)`. The general "principle" is not formalised beyond this one scheme, and the paper does not prove that (i*) + (TOL) + conservativeness has a model. (It has: take f(X) = the members of X at or below the first N_P-gap of X ∪ {c, c′} when X is feasible; adding a point below a P-member cannot create or remove the first gap when N_P is |x − y| < ε. This check is mine.)

6. (TOL) is stated with N_P(x_1, x_2) on the first two variables only. Tolerance for every pair in the context follows by axiom (I) (permutation of the list) and universal instantiation, which the paper does not remark.

7. Cross-reference error: p. 30 refers to "the example of Sect. 3.4" for the "winning finalist" predicate; the example is in §3.2.2 (pp. 21–22).

8. Priority. Gaifman says of the `[C]φ` notation: "As far as I know, scheme (C) has not been used before" (p. 19). He does not compare with McCarthy's `ist(c, p)` or with bounded-resource proof systems. Not checked here.

## What a kernel that counts should take from it

1. Two candidate judgements, both from the paper, and they differ.
   - Per-line side condition (adopted, p. 32): judgement `Γ ⊢ α` in ordinary first-order logic over wffs with `[C]`; side condition on every line: for all `C ∈ cont(line)`, C is feasible. The checker needs a decision procedure for `Fsble` on closed context lists: for F with N_F = successor, 0 ∈ F, θ ∉ F, `Fsble({t_1,…,t_q})` iff `{0, θ} ∪ {val t_i}` restricted to [0, θ] is not all of [0, θ]. For closed numerals this is decidable by sorting; it holds trivially when q < θ − 1.
   - Whole-derivation side condition (brute force, pp. 16–17): the set of terms occurring under F anywhere in the derivation must not contain a full chain 0, 1, …, θ. Size measure: number of distinct F-arguments in the derivation. Bound: < θ + 1. Under this judgement the theorems are not closed under modus ponens, which is the behaviour Parikh-style length bounds also have.
   The kernel's "derivable in at most k steps" is a third judgement. Gaifman's measure is coarser than step count in one direction (a derivation with k modus ponens steps mentions at most O(k) F-arguments if terms are numerals, so short derivations are brute-force-admissible) and not comparable in the other (a derivation can be long and mention few numerals).

2. The internalised form avoids side conditions: take (TOL) as an axiom scheme with antecedent `Fsble_q(x_1,…,x_q)`. Then every derivation is admissible and the Sorites fails because the needed instance has a false antecedent. For the kernel this is the cheapest design to test first: add a context-indexed feasibility atom `F_C(t)` (for `[C]F(t)`), rules (I)–(V) as rewriting of indices (index = finite set of terms, union on nesting), and (TOL) guarded by a computable `Fsble`.

3. Test cases.
   - `[0,1](F(0) → F(1))` derivable; `[0,…,θ](F(0) → F(θ))` not derivable, and `[0,…,θ]`-tolerance instance has antecedent `Fsble(0,…,θ)` refutable.
   - `F(0) → F(1)` (default scope, i.e. `[0]F(0) → [1]F(1)`) not derivable from (TOL) + (i*).
   - From `[C](F(a) → F(b))` and `[C′](F(b) → F(d))` with C ≠ C′, `F(a) → F(d)` under any context not derivable (p. 21).
   - First-half/second-half (p. 17): under the brute-force judgement, `F(0) → F(θ/2)` and `F(θ/2) → F(θ)` each admissible, their cut not. Under the per-line judgement the corresponding lines are `[0,…,θ/2](…)` and `[θ/2,…,θ](…)`, both feasible, and their cut is ill-formed (contexts differ) rather than over budget.
   - Singleton cutoff (item 4 above): the kernel's model checker over a small θ (say 8) should exhibit, for any f satisfying (i*) + (TOL), an a with `[a]F(a)`, `¬[a+1]F(a+1)`, and `[a, a+1](F(a) ↔ F(a+1))`.

4. An obligation the paper leaves open and a counting kernel could discharge: localized completeness (p. 32) is a statement that a proof can be normalised so that no context list appears except instances of those in Γ and β. Formalise cont, feasibility and the Hilbert system, and prove or refute it. It is the only claim in the paper with proof-theoretic content, and it is unproved.

5. What not to take: the paper gives no relation between the size of a context and the number of inference steps, and no theorem of the form "any derivation of ⊥ has size at least …". For that the sources are Parikh and Sazonov.
