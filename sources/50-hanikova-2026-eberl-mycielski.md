# Haniková 2026, Eberl 2022, and Mycielski's Locally Finite Theories

Notes on two recent papers read in full from the primary PDFs/texts, and what they clarify about Vopěnka's AST and Mycielski's
locally finite theories (`MAP.md` §1.6) before building the many-series partial-term calculus (`CALCULUS.md`).

---

## 1. Zuzana Haniková 2026, "Vopěnka's Alternative Set Theory as a framework for feasible numbers"

- **Citation.** Z. Haniková, "Vopěnka's Alternative Set Theory as a framework for feasible numbers", `arXiv:2603.02859v1`
  (March 2026), 16 pp.
- **Read.** Full text, all 16 pages (`2026-hanikova-vopenka-alternative-set-theory-as-framework-for-feasible-numbers.txt`).
- **What AST gets right and what it misses.**
  1. AST is a classical two-view (set vs. class) theory whose set layer is `ZF_fin` (hereditarily finite sets; negation
     of classical Infinity is a theorem) and whose class layer adds comprehension for non-normal formulas, the
     **prolongation axiom** (every countable class function extends to a set function), the axiom of cardinalities,
     strengthened induction, and a class well-ordering axiom. Sochor (1983) proved AST conservative over `ZF_fin` for
     set formulas; AST is nevertheless mutually interpretable with third-order arithmetic (Sochor 1982). The axioms
     and these results are in [`52-vopenka-ast.md`](52-vopenka-ast.md), read from Sochor I–III and Pudlák–Sochor.
  2. The finite natural numbers `FN` (those `n ∈ N` every subclass of which is a set) form a **countable proper semiset**
     inside a formally finite `α ∈ N \ FN` (AST proves `N − FN ≠ ∅`; whether `FN` is standard depends on the model): `0 ∈ FN`, `FN` is closed under successor, and `α ∉ FN`.
  3. **First mismatch with Esenin-Volpin (§5, p. 9):** In AST ("limit universe"), `FN` is closed not only under `+` and
     `·` but also under **exponentiation** (`α^β ∈ FN` for `α, β ∈ FN`, Vopěnka 1979 p. 62, proved in a few paragraphs via
     `P(P(P(α ∪ β)))`). Consequently *every* closed arithmetical term—including $10^{12}$ and Bernays's $67^{257^{729}}$—is
     provably in `FN` by a short proof. Vopěnka's brief remark on "witnessed universes" (postulating a proper semiset
     inside a concrete closed term like $67^{257^{729}}$, p. 9) is classically inconsistent, directly: AST proves `c ∈ FN`
     for every closed term `c`. It was never developed by the Prague group. (The page references to Vopěnka's book are
     Haniková's; the book was not obtained.)
  4. **Second mismatch (§5.1, pp. 11–14, via Dummett's "weakly infinite, weakly finite" totalities):** Dummett (1975)
     asked for a totality with a well-order having no last element (weakly infinite) and a well-order having no $n$-th
     element for some finite ordinal $n$ (weakly finite). In AST, `FN` is weakly infinite, and in the ordinal class `Ω`
     its least upper bound `ω = min(Ω \ FN)` is a *formally finite set* on the set view—**but** on the class view (the
     only view where `FN` and class well-orders exist!), `ω` has infinitely many predecessors (`FN` itself), so `FN`
     cannot be simultaneously weakly infinite and weakly finite in a single view without dissociating "finite" from
     "not infinite" (p. 13).
  5. **Crucial quotation highlighted on pp. 2–5:** Haniková quotes Esenin-Volpin 1970 p. 7 and p. 9 fn.: embedding the
     feasible series `F` inside `{0, ..., 10^12} ⊂ N` creates the paradox of exhausting an unending process, *unless*
     `F`-numbers and `N`-numbers are kept in **distinct sorts** and their step-by-step identification `m ≃ n ⇒ m' ≃ n'`
     is recognized as an ongoing temporal process (`m' ≃ n'` can appear only *after* `m ≃ n` has appeared), **never a
     completed Platonist function**.

---

## 2. Jan Mycielski (1981, 1986) and Matthias Eberl (2022)

- **Citations.**
  - J. Mycielski, "Analysis without actual infinity", *J. Symbolic Logic* 46(3), 1981, pp. 625–633 (`10.2307/2273760`).
  - J. Mycielski, "Locally finite theories", *J. Symbolic Logic* 51(1), 1986, pp. 59–62 (`10.2307/2273942`).
  - M. Eberl, "Infinity is Not a Size", `arXiv:2208.13732v1` (2022), 16 pp.
- **Read status.** Full text of Eberl 2022 (all 16 pages). Mycielski 1981 and 1986 have since been read in full from
  the papers: see [`51-mycielski-1981-1986.md`](51-mycielski-1981-1986.md), which supersedes what this note first said
  about them from abstracts and from Eberl.
- **Core mechanism.**
  1. **Mycielski's two theories.** The 1981 `FIN` is one-sorted arithmetic with constants `ω_p` (`p` rational),
     unrelativised quantifiers and, in its finite models, a saturating top `n* = n`. The predicates `Ω_q` and regular
     relativisation belong to the 1986 `FIN(A)` only: inner quantifiers get strictly larger indices, and each function
     symbol of the language maps `Ω_p` into `Ω_q` for `p < q` (axiom 4). A theory is *locally finite* if every finite
     part has a finite model. That a finite part of `FIN(A)` has one is proved (1986 p. 61) from a finite model of the
     Herbrand instances of the Skolemised axioms (this is where `Con(A)` enters), with the domains interpreted as
     term-depth layers and the depths chosen by Ramsey's theorem so that the exchange schema (5) holds. "Only finitely
     many indices occur" is why the problem is finite; it is not the proof.
  2. **Eberl's dynamic potentialist model theory (2022 §3.2, read in full):** Instead of syntactic predicates `Ω_i`,
     Eberl interprets unmodified FOL formulas over a directed system of finite stages `(M_i)_{i ∈ I}` equipped with an
     "indefinitely large relative to context" relation `C ≪ i`:
     $$M_I \models_\ll \forall x_n\, \Phi[\vec{a} : C] \iff \forall b \in M_i,\; M_I \models_\ll \Phi[\vec{a}b : C, i] \quad (\text{for } C \ll i).$$
     When `≪` contains enough witness stages, FOL is sound, complete, and locally finite (§3.2.2, p. 10–11), and in §3.3
     (p. 14) equality between closed terms and numerals `S^n 0` is resolved dynamically along stage transitions rather
     than completed all at once.
  3. **Direct bridge to Esenin-Volpin 1981 pp. 280–282 (read from typescript scans):**
     On p. 280, Esenin-Volpin states that an arrow `x̄ → φ(ȳ)` requires `rg(x̄)` to be **"semi-closed"**: for every value
     `y` of `ȳ`, `φ(y)` belongs to `rg(x̄)`, *"which does not entail that φ(φ(y)) shall be a value of x̄"*. Assigning
     weights `w(x̄) > w(ȳ)` on `wdc` arrow graphs sets `rg(x̄) = {d : f(d) ≤ m + w(x̄)}`. This resembles `FIN(A)` in
     bounding each quantifier occurrence by a domain that the next domain's functions land in, and differs in what
     matters: the `Ω_q` are uninterpreted predicates indexed by a dense order, with no numeric bound, no base point and
     no metric (`FIN(A)` is consistent with every `Ω_q` being the whole universe), while Esenin-Volpin's ranges are
     initial segments whose index counts function applications. Mycielski's schema (5) and Lemma 3.1 are
     biconditionals between regular relativisations with all bounds above the parameters' domain; they do not split
     into a restriction rule and an extension rule. Esenin-Volpin 1981 p. 302 has `(Res)` (`∀x^c B ⊃ ∀x^b B`, `b < c`,
     sound on prefixes) and `(Ext)` (`∀x^b B ⊃ ∀x^c B`, which fails at the boundary, p. 306). The comparison is worked
     out in [`CALCULUS.md`](../CALCULUS.md) §3.2.
