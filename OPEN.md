# Open

The hard things that remain. A milestone counts only if it closes or narrows one of these.

## The graded calculus

1. **A base theory for the graded calculus (the analogue of Mycielski's Theorem 3.2).** Mycielski 1986 proves
   `A ⊢ σ` iff `FIN(A) ⊢ σ'` for every regular relativisation `σ'`. The graded calculus has no such theorem. Precise
   form: let `A` be the ungraded theory in the logic of partial terms (`0 ∈ K`, `∀x^K ∃y^K (y = S x)`,
   `∀x^K ∃y^N (y = exp x)`), and for a graded formula `φ` let `φ°` erase the grades. Soundness in the stage
   `K = N = ℕ` gives: if the graded theory proves `φ` then `φ°` is true there. Wanted: for which sentences `σ` with
   `A ⊢ σ` is there a grading `σ'` (inner binders at larger grades) that the graded theory proves, and how many grades
   does it need as a function of the size of the proof of `σ`? The conjecture is that a cut-free proof of `σ` can be
   graded with one grade per successor instance, so the number of grades is the Herbrand complexity of `σ`, and that
   without an exchange schema nothing better is possible. Mycielski gets all gradings at once from schema (5), paid
   for by Ramsey; that schema is false in the stages here.

2. **Uniform shift.** The lower bound (`reach_needs_laws`) counts axiom leaves of a tree. Esenin-Volpin 1981
   pp. 306–307 proposes `SP1_d`: a closed theorem implies its uniform shift by `d` grades, for `d` below a fixed bound
   and with the model parameters increased. If a shifted copy of a lemma costs one line, "`K` reaches `θ`" plausibly
   has a derivation with `O(log θ)` lines (lemma `L_{2k}` from `L_k` and its shift), while still using `θ − m` distinct
   grades. Open: state the shift rule with its cost so that soundness holds stage by stage, and decide whether the
   bound survives as a bound on lines, on distinct grades only, or on the largest grade written. `ZfTransfer.lean`
   shows that on the numeral sort the upward shift preserves existential formulas, the downward shift universal
   ones, and that both fail for an `∃∀` sentence; that does not yet give a rule for derivations (see item 13).

3. **Completeness beyond one stage.** `stage_complete` is per stage and uses the stage's diagram. No calculus sound
   in ℕ is complete for truth in all finite stages (`hasLast_*`). What is not done: completeness of the rules
   without a diagram against abstract graded partial structures (arbitrary carriers, nested ranges, strict partial
   functions), which will need infinite or Kripke models since the logic has no excluded middle; and Mannucci's
   question of a model theory for feasibly consistent theories in general.

4. **What ordinary arithmetic costs in grades.** `MSPT.md` reports line counts of guarded addition and order laws in
   the Rust formulation. In the Lean calculus the only cost theorem is for reaching a numeral. Wanted: the exact
   grade cost of a family of ordinary statements (for instance commutativity of `+` on the grade-`w` range, or
   existence of quotient and remainder), as an iff like `arrived_iff`.

5. **One calculus, not two.** The Rust checker `mspt_check` uses the definedness premise with grades solved at the
   root; the Lean calculus uses a membership premise. No translation is proved in either direction. Either prove
   that every derivation `mspt_check` accepts yields a Lean derivation, or replace the checker by an export of Lean
   derivations.

## Proof-size results inherited from waves one and two

6. **Sazonov with bounded cuts.** The cut-free lower bound `2^1024` is mechanised (`feas_metatheorem`). With
   `Δ₀` cuts whose bounds mention earlier eigenvariables the bound collapses to 1,026 leaves; with one cut whose
   bound is closed it halves. No theorem states a syntactic class of cuts for which a bound of the same order
   survives. Sazonov's own question about normalisation in `NK′` is untouched.

7. **Parikh 2.2 from actual proofs.** `parikh_22a/b` take a numerical elimination trace as a hypothesis. The
   translation from a `T_1` derivation to such a trace (epsilon substitution, deskolemisation) is not mechanised, so
   the repaired bound is not yet a theorem about derivations. Whether a single-tower bound holds when the rank is
   read as `1 + max #Q(A)` is open.

8. **Shortest refutations.** The exact minima in `APPARENT.md` are for a six-rule implication/universal calculus,
   computed by trusted code. Extending them to the full rule set needs either a cost-nonincreasing elimination of
   the other rules or a search over them.

9. **Apparent contradictions.** Structural collation is cheap on the 124-line refutation, so that mechanism does not
   block it. Esenin-Volpin's identifications are also semantic (an atom with a singleton, events denoted by
   different termoids) and modal (must, may, has arrived). No checker models those.

## Set theory

10. **Which 1961 system, and does it reach ZF?** Read literally, the 1961 Replacement proviso `u ≡_* v` is identity
    once exact pairs exist (`incoming_identity`), so the printed `ZF⁻` is set theory without Extensionality and with
    identity-Replacement, which by Scott's theorem is interpretable in Zermelo set theory; a consistency proof of it
    would not give `Con(ZF)`. The 1960 and 1970/1981 systems have the symbol `q` and do derive coextensional
    Replacement (`q_gives_coext_replacement`). Scott's paper was not obtained; his results are quoted from Kreisel's
    review and later accounts. Open: read Scott 1961 and check that his interpretation covers the pair symbol and
    Dedekind Infinity over empty sets as printed in 1961.

11. **Replacement beyond bounded degree growth.** In graded ranges a single-valued matrix has a collector at grade
    `g` exactly when every output has degree below `g` (`replacement_iff`), and a fixed slack `c` works for all
    inputs exactly when the function raises degree by at most `c` (`fixed_cost_iff`). A function defined by
    recursion on the process that doubles bracket depth needs slack growing with the range (`T_graded_iff`), which
    no weight constraint of difference form expresses. So a range-model verification of Replacement is a proof from
    Power, Separation and a growth bound on the matrix. Open: is the theory that such models verify (Replacement
    only for matrices of bounded degree growth) interpretable in Zermelo set theory? If so the 1981 construction
    cannot reach ZF even with `q`; the unpublished 1969 deposit that p. 289 defers to would have to supply growth
    bounds for arbitrary matrices.

12. **Range extension.** `(Ext)` for all formulas holds only when the two ranges coincide, and for the successor
    presentations of clause A it is sound exactly when it is redundant (`ca_ext_iff`). The compatibility of Carnap
    extensions that 1981 p. 305 leaves unproved is settled here only for single `∀∃` successor arrows. Open: the
    general case for a regular system of texts; and, under the depth discipline of pp. 293–295, whether any
    non-vacuous `(Ext)` instance with an inner witness quantifier is true.

13. **Shift locality.** `SP1` holds for existential and `SP2` for universal formulas and both fail for an `∃∀`
    sentence at every bound (`sp1_fails`, `sp2_fails`). Open: the least `N(r)` such that sentences of quantifier
    rank `r` cannot distinguish the bound `m` from `m+1` for `m ≥ N(r)`. This is the same question as item 2 seen
    from the model side.

14. **The quotient, mechanised.** That Pair, Union, Power and Separation survive the extensional quotient `Sim` is
    argued in prose in `ZF.md`; only degree preservation and Extensionality are in Lean. The functional needing
    tower slack is also prose.

15. **The series `K_l`.** Nothing here addresses the 1961 series obtained by counting each event of `K` `l` times
    with `l = 2^(l₀+k)`, or the supplementary axiom about the empty tail of seeds (pp. 206–209).
