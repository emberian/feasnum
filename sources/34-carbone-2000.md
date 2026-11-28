# Carbone 2000, "Cycling in proofs and feasibility"

**Citation.** A. Carbone, "Cycling in proofs and feasibility", Transactions of the American Mathematical Society 352 (2000), no. 5, 2049-2075. PII S 0002-9947(99)02300-4, DOI 10.1090/S0002-9947-99-02300-4. Electronically published 8 September 1999; received 13 June 1997, revised 21 January 1998.
**Text.** `/Users/ember/paperbin/carbone2000-cycling-in-proofs-and-feasibility.pdf` (+ `.txt`). Born-digital AMS pdf; the text layer is exact for prose. Two-dimensional proof figures and stacked exponents are flattened in the `.txt` (for example `F ((ss0)2^2^2)` appears with exponents on separate lines); the logical-flow-graph pictures are absent from the text layer. Free at https://www.ams.org/journals/tran/2000-352-05/S0002-9947-99-02300-4/.
**Read.** Full text of the `.txt`, all sections 1-6 and the references. I did not render the figures; where a proof figure matters I reconstructed it from the flattened text and say so.

## What it says

### The systems

Parikh's theory as she recalls it (p. 2050): to PA (language 0, s, +, ∗, <, =) add F and

> (i) F(0), (ii) F(x) → F(s(x)), (iii) F(x) ∧ F(y) → F(x + y), (iv) F(x) ∧ F(y) → F(x ∗ y), (v) x = y → (F(x) → F(y)), (vi) F(x) ∧ y < x → F(y), (vii) ¬F(θ),
> where θ is some fixed variable-free term in the language of PA. Call this theory PA_F.

Footnote 2: "axiom (iii) can be derived from (iv),(vi) and the axioms of PA; axiom (v) can be derived from (ii) and (vi)." Note that this F IS closed under + and ∗ and downward closed. Induction is for F-free formulas only (the PA-axioms are F-free, p. 2052).

Her sequent version T_F (pp. 2052-2053). T is sequent PA; "it is sufficient that the theory be strong enough to prove arithmetical equalities and inequalities" (p. 2051). Sequents are multisets; no weakening or exchange (side formulas in axioms do that job). Axioms:

> (i) logical axioms of the form A, Γ → Δ, A, where A is an F-free formula;
> (ii) special logical axioms of the form F(t), Γ → Δ, F(t), where t is some arbitrary term;
> (iii) equality axioms [...];
> (iv) PA-axioms of the form Γ → Δ, A, where A is an arbitrary non-logical axiom of PA (note that the formula A is F-free) [...];
> (v) a special axiom of the form Γ → Δ, F(0).

Logical axioms on F-formulas are atomic only. Rules: the usual logical rules, Cut, Contraction, and the special rules (p. 2053), each with F(...) in the succedent:

> F:equality: from Γ1 → Δ1, r = t and Γ2 → Δ2, F(r) infer Γ1,2 → Δ1,2, F(t)
> F:inequality: from Γ1 → Δ1, t < r and Γ2 → Δ2, F(r) infer Γ1,2 → Δ1,2, F(t)
> F:successor: from Γ → Δ, F(t) infer Γ → Δ, F(s(t))
> F:plus: from Γ1 → Δ1, F(r) and Γ2 → Δ2, F(t) infer Γ1,2 → Δ1,2, F(r + t)
> F:times: from Γ1 → Δ1, F(r) and Γ2 → Δ2, F(t) infer Γ1,2 → Δ1,2, F(r ∗ t)
> F:elimination: from Γ → Δ, F(θ) infer Γ → Δ.

T_F⁻ is T_F without F:elimination (p. 2064). T_F* replaces F:elimination by "from Γ → Δ, (∀x)F(x) infer Γ → Δ" (p. 2072), the consistent "there is a non-feasible number" theory. T̃_F is T_F without F:inequality and F:equality (p. 2073).

### What is counted

p. 2052: "a proof in the sequent calculus is intended to be a tree of sequents [...] every occurrence of a sequent in the proof other than the end-sequent is used exactly once as a premise of an inference."

p. 2054: "To measure complexity of proofs we will use in the sequel is the number of lines, i.e. the number of nodes in the tree-like structure of the proof." N(Π) denotes "the number of sequents in a proof Π" (p. 2057).

So: tree-like, number of sequent occurrences, cut allowed, contraction counted as a line, size of formulas and terms not counted.

### Logical flow graph, cycles

Section 3 (pp. 2054-2056), after Buss 1991. Nodes are occurrences of (sub)formulas ("s-formulas") in the proof. Edges: in an axiom A, Γ → Δ, A from the left A to the right A; in every inference from each antecedent side formula below to its copy above, and from each succedent formula above to its copy below; for auxiliary formulas likewise by polarity; in a special rule "from each auxiliary F-formula in the upper sequent(s) to the main F-formula in the lower sequent"; in a cut "from the cut formula A in the succedent of the left-hand upper sequent to the occurrence of A in the antecedent of the right-hand upper sequent"; and edges are inherited by subformulas with orientation reversed on negative occurrences. An F-path is a path through atomic F-formulas. "A cycle is a directed path with common starting and ending node." (p. 2056) "In [5] it is proved that cut-free proofs are acyclic [...] There it is also proved that contraction-free proofs (possibly containing cuts) are also acyclic." A cycle therefore needs a cut and a contraction; in the examples it is a contraction on a quantified formula ∀x(F(x) ⊃ F(...)) that is later cut.

### Parikh's and Dragalin's bounds as she states them

**Theorem 4.1** (p. 2057, "Concrete consistency of T_F", attributed to Parikh). "Let Π be a proof in T_F of the sequent → B. The formula B does not contain F. There exists a primitive recursive function f such that if val(θ) > f(Π), then there is a proof Π' : → B in T. Here f(Π) indicates that the arguments of f are parameters in the proof Π."

With e_t(0,n) = n, e_t(i+1,n) = t^{e_t(i,n)} (p. 2057):

> Parikh's bound (computed for a Hilbert's style formalization of T_F) can be expressed as val(θ) > e_2(e_2(½·k·(k+1), r)·n, 1), where k is the number of axioms of the form A(t) ⊃ ∃xA(x) occurring in the proof and such that A contains the F symbol, r is the number of quantifiers occurring in formulas A of the form described above and n is the number of occurrences of the special axioms of the form (ii) and (v) in Π;
> Dragalin's bound is expressed as val(θ) > e_2(e_4(39·N(Π), 39·N(Π)), 1).

Footnote 4: "For the theory of feasible numbers defined as PA_F but not containing axioms (iii) and (iv), Parikh improves the lower bound to val(θ) > n·e_2(½·k·(k+1), r), while Dragalin obtains e_2(e_4(30·N(Π), 30·N(Π)), 1)."

So Parikh counts three things, none of which is the total number of lines: k = number of ∃-introduction axioms on F-formulas, r = number of quantifiers in those formulas, n = number of uses of F-axioms. Arithmetic steps in PA are free. Dragalin counts all lines. "Parikh computed [it] using the Hilbert-Ackermann's ε-substitution method and [...] Dragalin using cut elimination." I have not checked these formulas against Parikh 1971 or Dragalin 1985; they are Carbone's restatement.

### The two short proofs

**Example 4.1** (pp. 2058-2060). p(0,x) = x, p(n+1,x) = p(n,x) ∗ p(n,x), so val(p(n,x)) = x^{2^n} and val(p(2^n, ss0)) = 2^{2^{2^n}}. Claim: "for all n ≥ 1 there exists a T_F-proof Π : → F(p(2^n, ss0)) containing exactly one application of the F:times rule and two applications of F:successor, and such that N(Π) ≤ 10·n + 7." "This implies that there is no function f depending only on the number k of F-rules used in the T_F-proof, such that f(k) bounds the value of θ in Theorem 4.1." "The proof we describe contains exactly 2·n cycles."

Construction: prove → (∀x)(F(x) ⊃ F(x²)) once (one F:times, one contraction). For each j, prove the building block (∀x)(F(x) ⊃ F(x^k)) → (∀x)(F(x) ⊃ F(x^{k²})) with k = 2^{2^j}, by instantiating the hypothesis at b and at b^k and contracting the two copies of the hypothesis; cut the n blocks in series. Each block is 10 sequents. The contraction on the universally quantified hypothesis in each block, followed by the cut, produces two cycles per block.

Also claimed: an acyclic proof "containing exactly n applications of the F:times rule with no cycles and such that N(Π) is O(2^n)", and a cut-free proof with "exactly 2^n applications of the F:times rule with no cuts (and therefore no cycles) and such that N(Π) is O(2^n)" (see "unclear" below).

Remark 4.2: "all natural numbers can be proved to be feasible with essentially only one use of the F:times rule. Moreover, notice that a similar example could have been built by using either F:successor or F:plus instead of F:times."

**Example 4.2** (pp. 2060-2063), "a construction due to Solovay". e_z(0,x) = x, e_z(n+1,x) = z^{e_z(n,x)}.

> To prove → F(e_2(n,2)), we define the predicates F_0, F_1, ..., F_n as follows: F_0(x) as F(x) and F_i(x) as (∀z)F_{i−1}(z) ⊃ F_{i−1}(z^x), for all i = 1, ..., n. We can think of the F_i's as initial segments of the set of natural numbers, such that F_i ⊃ F_{i+1} (for i = 0 ... n − 1) and where F_i is closed under exponentiation with respect to numbers in F_{i+1}. We do not add to the language of PA either the multi-exponential function or the predicates defined above, but we suppose to use their definition in Peano Arithmetic. Therefore, to be precise we do not prove F(e_2(n,2)) but a formula of the form (∃y)("y = e_2(n,2)" ∧ F(y)), where "y = e_2(n,2)" is defined in Peano Arithmetic. A rigorous formalization of what follows should take care of this fact.

Two properties: F_i(x), F_i(y) → F_i(x·y) (because (z^x)^y is z^{x·y}), and → F_i(2). Then F_0(2), F_1(2), ..., F_n(2) → F_0(e_2(n,2)) in O(n) lines and n+1 cuts. The proof of → F_1(2) is F(b), F(b) → F(b²) by F:times, contraction, ⊃:right, ∀:right; again exactly one F:times in the whole proof.

Remark 4.3 (p. 2063): "The number of steps in the proof of → F(e_2(n,2)) is O(2^n). In fact, notice that the number of steps in a proof of → F_k(2) is O(2^k) (in particular, the sequent → F_k(2) has an exponential number of atomic sub-formulas O(2^k)) and of F_0(2), F_1(2), ..., F_n(2) → F_0(e_2(n,2)) is O(n). By using logical axioms which are defined on formulas of arbitrary logical complexity other than atomic, we would be able to obtain proofs of → F_k(2) of O(k) steps and therefore a proof of → F(e_2(n,2)) of O(n) lines." The proof has "formulas having at most n nested quantifiers, containing 2^{n−1} cycles" (p. 2062).

Remark 4.4: "The construction proposed above explains why the bound found by Parikh is sensitive to the number of quantified F-formulas and to the number of nesting of quantifiers in them. From the construction, it follows that such bound cannot be essentially improved (for Peano Arithmetic) by reducing it to a fixed iterated exponential function f in the number of quantified F-formulas, the number of nesting of quantifiers in them and the number of F-formulas applied in the proof. [...] In the construction we do not require the exponential function to be total, therefore the bound holds for all theories in which such a function can be defined."

Remark 4.6: "Parikh's bound depends only on the number of steps in proofs involving F-formulas. Dragalin's bound takes into account the number of steps formalized in Peano Arithmetic as well. It remains open if such a bound is in fact optimal or not."

### The lower bound for acyclic proofs

**Theorem 5.1** (p. 2064). "Let Π : → F(m) be a proof in T_F⁻ without cycles. Then there is a proof of at most O(N(Π)²) lines in T, of → m < t ∨ m = t where t is a term in the language of arithmetic 0, s, +, ∗ which contains at most 2^{O(N(Π))} symbols. In particular, there is a constant c > 0 so that any proof of → F(m) in T_F (T_F*) with ≤ c·log log m lines must contain a cycle."

Proof (pp. 2065-2071). Replace each atomic F(t) by t ≤ u, with u a term over fresh auxiliary variables x_i, by induction on the proof: F(0) becomes 0 ≤ 0; F-rules become the monotonicity rules ≤:successor, ≤:plus, ≤:times, ≤:equality, ≤:inequality; an axiom F(t) → F(t) becomes t ≤ x_i → t ≤ x_i; a contraction on positive occurrences t ≤ u, t ≤ s is handled by weakening both to t ≤ u + s; on negative occurrences by identifying the variables. At a cut on an F-formula the two sides carry different bounds, so the result is only a "proof structure". The auxiliary variables are then solved for: a negative occurrence t ≤ x_i in a cut formula takes the term u of its positive partner. Acyclicity of F-paths is exactly what makes this system of substitutions well-founded: "If there were ever a time in which all the u's contained critical variables, one could find a cycle by stringing together a sequence of such paths. The argument is easier to imagine than to read, and we omit the details." (p. 2070). Substitution through cuts and negative contractions duplicates terms, giving 2^{O(N)} symbols. Since a term over 0, s, +, ∗ of value ≥ m has at least b·log m symbols, N ≥ c·log log m.

So an acyclic proof with cuts can reach F(m) for m up to about 2^{2^{O(N)}}: double exponential in the number of lines. A proof with cycles can reach a tower of height linear in N (Example 4.2 with non-atomic axioms). A cut-free proof builds its bounding term one symbol per line.

**Theorem 5.8** (p. 2072). "Let Π : S be a proof in T_F*. The sequent S does not contain F and Π does not contain F-paths which are cyclic. Then there is a proof Π' : S in T such that N(Π') is O(N(Π)²)." Conservativity of the nonstandard-number theory over T with quadratic cost for acyclic proofs; in general (cut elimination or ε-theorem) the cost is non-elementary.

Section 6 (pp. 2073-2074): with F:inequality, T_F proves in O(n) lines the F-free sequent → ¬θ < p(2^n, ss0) (from Example 4.1, F:inequality and F:elimination), "such proof does not contain enough information on which any proof in Peano Arithmetic of the inequality ¬θ < p(2^n, ss0) can be based (in fact, no property of the structure of θ has been taken into account)". Conjecture ("It seems plausible"): for T̃_F, a proof Π of an F-free S yields either a T-proof of S or a T̃_F-proof of the empty sequent, in O(N(Π)²) lines.

## What is unclear or disputed

- Term size is not counted, and in Example 4.1 it carries the whole construction. The closed term p(2^n, ss0) over {0, s, ∗} has about 3·2^{2^n} symbols; the end-sequent of the "10·n + 7 line" proof is itself doubly exponential in n, and so are the cut formulas (∀x)(F(x) ⊃ F(x^k)) for k = 2^{2^j}, where x^k abbreviates p(2^j, x) with 2^{2^j} occurrences of x. In symbols, Example 4.1 is a proof of size at least 2^{2^n} of the feasibility of a number of value 2^{2^{2^n}}: single-exponential compression, which the cut-free F:times tree with term sharing also achieves. Only the line count is 10n + 7. The same holds for the phrase "for any arbitrary representation of the natural number n in the language of arithmetic" (p. 2057).
- The count for the cut-free comparison proof in 4.1 looks off by one exponential. "the complete binary tree [...] of height n having as leaves the derivable sequent → F(ss0) and as internal nodes the sequents obtained by applying the F:times rule" proves → F(p(n, ss0)), value 2^{2^n}, not → F(p(2^n, ss0)). For p(2^n, ss0) the tree-like cut-free F:times proof has height 2^n and 2^{2^n} leaves. This is consistent with her own Theorem 5.1 only for proofs with cuts (2^{O(N)} symbols); a cut-free proof produces one term symbol per F-rule. [My reading; the text says "exactly 2^n applications of the F:times rule with no cuts [...] N(Π) is O(2^n)".] Likewise I could not reconstruct the acyclic proof with "exactly n applications of F:times" and O(2^n) lines; the text only says it results from eliminating the contractions on quantified cut formulas.
- Example 4.2 is not carried out in T_F. Exponentiation is not in the language; z^x in F_i(x) stands for a PA-definition, the proved formula is (∃y)("y = e_2(n,2)" ∧ F(y)), and the identity (z^x)^y = z^{x·y}, on which closure of F_i under multiplication rests, must be proved in PA for the defined graph, with the F:equality rule transporting F along it. "A rigorous formalization of what follows should take care of this fact." (p. 2060). The line counts O(2^n) and O(n) are for the schematic proof with exponentiation treated as a term former. Remark 4.5 asserts that passing to a closed term δ of the language with "e_2(n,2) = δ" provable in PA costs "a constant number of steps"; no such δ of size less than about e_2(n−1,2) exists in {0, s, +, ∗}, and the number of PA-lines needed to prove the equality is not discussed.
- "We show that Parikh's bound is optimal" (p. 2050) is established in the sense of Remark 4.4: the tower in (k, r) cannot be replaced by a fixed-height tower. It is not shown that the specific function e_2(e_2(½k(k+1), r)·n, 1) is attained. For Dragalin's bound in N(Π) optimality is stated as open (Remark 4.6).
- The decisive step of Theorem 5.1 is omitted ("we omit the details"), and the 2^{O(N)} term-size estimate is argued in prose ("It is not too hard to check that suitable estimates are obtained").
- Theorem 5.1 is stated for T_F⁻, and its last sentence for "T_F (T_F*)". In T_F with F:elimination, → F(m) is provable by first deriving the empty sequent, which needs F(θ); the "in particular" clause must be read for proofs not using F:elimination, or with θ ≥ m.
- F in this theory is closed under + and ∗ and is downward closed (axioms (iii), (iv), (vi)). The repository's background statement that lemmas like ∀x(F(x) → F(x+x)) are unavailable does not apply to Parikh's theory as Carbone gives it: there F:plus is a primitive rule and F(x) → F(x+x) is a three-line derivation.

## What a kernel that counts should take from it

- Sequent system T_F as given on pp. 2052-2053 is a complete, small specification of a feasibility calculus: five F-rules plus F:elimination. Implement it with switches for each F-rule, since the paper's own variants (T_F⁻, T_F*, T̃_F, and footnote 4's theory without (iii), (iv)) differ exactly by those switches and have different bounds.
- Count at least four things per derivation and report them separately: (a) N = sequent occurrences (Carbone, Dragalin); (b) Parikh's triple (k, r, n): number of quantifier inferences whose principal formula contains F, quantifier count of those formulas, number of F-axioms/rules; (c) total symbols including terms; (d) number of contractions on formulas containing F that are ancestors of a cut formula. Example 4.1 has N = 10n + 7, n_F = 3, and symbols ≥ 2^{2^n}; a kernel that reports only N would call it short.
- Decide whether terms are trees or dags. With dag terms (let-bound or hash-consed), p(2^n, ss0) has size O(2^n) and the cut-free F:times derivation with sharing of subderivations has O(2^n) lines; with tree terms and tree proofs both are 2^{2^n}.
- Test cases with stated answers: (1) → F(p(4, ss0)) [the paper's worked case, value 2^{16}]: 27 sequents (7 + 2·10), one F:times, two F:successor, four cycles. (2) → F(p(2^n, ss0)) for n = 1, 2, 3: check N ≤ 10n + 7. (3) Solovay's F_i predicates: check that → F_k(2) has O(2^k) lines with atomic F-axioms and O(k) with general axioms, in a kernel where z^x is a function symbol with the axiom (z^x)^y = z^{x·y}; then redo it with exponentiation as a defined relation and record how many lines the arithmetic costs.
- A checkable structural invariant: compute the logical flow graph restricted to atomic F-occurrences and report whether it is acyclic. Theorem 5.1 then gives a certificate: from an acyclic derivation of → F(m) with N lines, extract the term t (size ≤ 2^{O(N)}) and a derivation of m ≤ t in the F-free system with O(N²) lines. This extraction is an algorithm (replace F(t) by t ≤ u, solve the cut constraints in topological order); implementing it gives a constructive witness that an acyclic "proof of feasibility" of m contains an explicit arithmetic upper bound for m. For cyclic derivations the kernel should fall back to counting, since the only general bound is the tower.
- A budget rule suggested by the three regimes: cut-free, value ≤ about 2^N (one term symbol per line, tree terms); acyclic with cut, value ≤ 2^{2^{O(N)}}; cyclic (contraction on quantified F-cut-formulas of nesting depth d), tower of height about d. A judgement "F(θ) not derivable in ≤ k steps" is therefore meaningless without also bounding the quantifier nesting of F-formulas in cuts, which is Parikh's r.
