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
     **prolongation axiom** (every countable class function extends to a set function), and a class well-ordering axiom.
     Sochor (1983) proved AST is conservative over `ZF_fin`.
  2. The finite natural numbers `FN` (those `n ∈ N` every subclass of which is a set) form a **countable proper semiset**
     inside a formally finite nonstandard `α ∈ N \ FN`: `0 ∈ FN`, `FN` is closed under successor, and `α ∉ FN`.
  3. **First mismatch with Esenin-Volpin (§5, p. 9):** In AST ("limit universe"), `FN` is closed not only under `+` and
     `·` but also under **exponentiation** (`α^β ∈ FN` for `α, β ∈ FN`, Vopěnka 1979 p. 62, proved in a few paragraphs via
     `P(P(P(α ∪ β)))`). Consequently *every* closed arithmetical term—including $10^{12}$ and Bernays's $67^{257^{729}}$—is
     provably in `FN` by a short proof! Vopěnka's brief remark on "witnessed universes" (postulating a proper semiset
     inside a concrete closed term like $67^{257^{729}}$, p. 9) is classically inconsistent for the exact Parikh/Solovay
     reason and was never developed by the Prague group.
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
- **Read status.** Full text of Eberl 2022 (all 16 pages, `eberl2022-infinity-is-not-a-size-mycielski-locally-finite.txt`),
  plus the published abstracts of Mycielski 1981 and 1986. **Not read from primary PDFs:** Mycielski 1981 and 1986 are
  behind JSTOR/Cambridge paywalls and are absent from the local paper archive; accounts of Mycielski's `FIN(T)` below are taken from
  Mycielski's 1986 abstract, `MAP.md` §1.6, and Eberl 2022 §§1.2, 3.2, and are marked accordingly.
- **Core mechanism and exact parallel with Esenin-Volpin 1981 pp. 280–288.**
  1. **Mycielski's `FIN(T)` (1986, via Eberl §1.2):** A first-order theory is *locally finite* if every finite subset of
     its theorems/axioms has a **finite model**. Given any consistent theory `T`, Mycielski relativizes bound variables
     to an indexed family of expanding finite domains `Ω_0 ⊂ Ω_1 ⊂ Ω_2 ⊂ ...` (in rational/dyadic indices): in
     `∀x ∈ Ω_i ∃y ∈ Ω_j Φ(x, y)` with `i < j`, every constructor or Skolem witness applied to elements of `Ω_i` lands in
     `Ω_j`, **without** requiring `Ω_i` itself to be closed under the constructor! Every finite deduction mentions only
     finitely many domain indices `Ω_{i_1}, ..., Ω_{i_k}`, so a finite initial segment of stages satisfies all axioms used
     in that deduction.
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
     weights `w(x̄) > w(ȳ)` on `wdc` (acyclic) arrow graphs sets `rg(x̄) = {d : f(d) ≤ m + w(x̄)}`—which is **Mycielski's
     graded finite-domain relativization `Ω_{m + w(x̄)}`**, discovered syntactically from substitution arrows rather than
     explicit sort indices! And where Mycielski's `FIN(T)` adds regular-relativization Indiscernibility/Exchangeability
     axioms between `Ω_i` and `Ω_j` (so local finiteness of the whole translated theory `FIN(T)` is equivalent to
     `Con(T)`), Esenin-Volpin 1981 p. 302 introduces `(Res)` (`∀x^c B ⊃ ∀x^b B`, `b < c`, sound on every finite prefix)
     and `(Ext)` (`∀x^b B ⊃ ∀x^c B`, `b < c`, which fails at the boundary on p. 306 unless `B`'s Carnap presentation is
     extendable or all witness grades are uniformly shifted via `SP1/SP2` on pp. 306–307).
