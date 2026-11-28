# QUESTIONS

Each question is stated so that a program, a proof assistant, or a search could settle it or bound it. "Known" means
read in a source in `sources/` or computed by `artifact/feas.py`; everything else is open as far as this repository
has established. File references are to `sources/`.

Notation. T₁[θ] is Parikh's theory: F(0), F(x) → F(Sx), equality for F, ¬F(θ), over a base with enough true
arithmetic to evaluate θ (`artifact/THEORY.md`). 2_h is a tower of h twos. For a size measure μ,
**L_μ(θ)** is the least μ-size of a refutation of T₁[θ].

---

## Q1. What is a step?

The sources count fourteen different things. The theorems are not about the same quantity.

| source | proof object | unit counted | cut | are terms and formulas counted |
|---|---|---|---|---|
| Esenin-Volpin 1959 (`01`) | derivation | symbols of the derivation, l (p. 252); a decidable atomic check or an infeasibly long propositional argument is "one step" (pp. 250, 259) | yes | yes, by definition of l |
| Esenin-Volpin 1960 §3.2 (`02`) | Kleene tree | instances of short-sort quantifier axioms ∀ᾱA(ᾱ) ⊃ A(β̄′) and variable-renaming ∀ᾱB(ᾱ) ⊃ B(β̄) (p. 99) | detachment fails across unaddable counts | no |
| Esenin-Volpin 1961 (`03`) | tree with substitution arrows | occurrences of formulas, l₀ (p. 206) | yes, but detachment needs an identification | no (arrow closure checked separately) |
| Esenin-Volpin 1981 (`06`) | regular system of texts (with Carnap rule) | max constant-termoid degree m_j, variable weight w_j (quantifier free-variable depth + subordination height) | restricted by weight-arrow acyclicity (`wdc`) | through termoid degree only |
| Parikh 1971 §1 (`10`) | any | symbols | yes | yes |
| Parikh 1971 §2 (`10`) | Hilbert tree | n occurrences of F(x) → F(Sx); k quantifier axioms on F-formulas; r their quantifier count | yes | no |
| Geiser 1974 (`22`) | Schütte/Tait tree with Carnap ω-rule | Skolem function s_T(n) = max urelement index in n-pruned subtree (T)_n | forbidden on standard pruned part Ť | no (qualitative: s_T : ℕ → ℕ) |
| Isles 1981, 1992 (`21`, `25`) | Prawitz natural deduction + substitution graph Γ_Σ | max function-label count along a directed path of Γ_Σ; absence of dangerous C-cycles; flow into induction-parameter ranges | yes, tracked in Γ_Σ | through path labels |
| Gandy 1982 (`20`) | sequence of concrete inscriptions (erasure allowed) | two budgets: step count and per-line bit width ≤ B (binary numerals) | yes | per-line width ≤ B bits |
| Orevkov 1982 (`33`) | sequent calculus | sequents: tree t, distinct l, height h | one cut vs none | no (his cut formula has 6·2^k − 4 connectives) |
| Dragalin 1985 (`23`) | classical tree deduction | v(π) = total formula occurrences in the tree (F-containing or not) | yes | no |
| Nelson 1986 (`30`) | Hilbert sequence, tautological consequence = 1 line | formulas η against ∃-rank τ; symbols in ch. 30 | via rank | not in ch. 18; yes in ch. 30 |
| Pudlák 1986 (`32`) | Hilbert sequence | symbols of the proof string, binary numerals | yes | yes |
| Orevkov 1990 (`24`) | linear (sequence/DAG) Hilbert derivation | l_F[D] = number of distinct formulas in D containing F | yes (F-free lines uncharged) | no |
| Sazonov 1995 (`11`) | normal natural deduction | symbols of the largest term | none | terms only; length unbounded |
| Buss 1998 (`35`), Magidor 2012 (`42`) | tree LK | strong inferences | by cut-formula depth | no |
| Carbone 2000 (`34`) | tree sequent calculus | sequents N(Π) | yes; cycles in the flow graph | no |
| Dean 2018 (`44`) | Fitch | lines | yes | no |
| `artifact/feas.py` | natural deduction DAG | lines, tree (= v(π)), l_F, (n, k, r₀, r), largest term, symbols, detours, collate | yes | reported separately |

**Q1a.** For each μ in {DAG lines, tree lines, symbols with formulas as trees, symbols with formulas as DAGs, largest
term, (n, k, r)}, give L_μ(2^1024) and L_μ(2_h) up to a constant. Known upper bounds from the artifact:

| μ | L_μ(2^1024) ≤ | L_μ(tower of height h) ≤ |
|---|---|---|
| DAG lines | 124 | 57h − 26 |
| tree lines | 525 | O(h²) (measured: 7605 at h = 16) |
| symbols, formulas as trees | 2494 | Θ(2^h) for this construction (3.1·10⁷ at h = 16) |
| largest term | 17 (θ itself) | 3h + 1 (θ itself) |
| n (uses of the successor axiom, tree form) | 1 | 1 |
| lines, normal derivations only | 13·2^1024 + 7 | at least val(θ) uses of the successor axiom (Parikh, r = 0); no schema written |

Lower bounds. Parikh's Theorem 2.2a as printed, n·e*(r, ½k(k+1)) ≥ val(θ), is not one: Q3a refutes it at k = 0 and
at r = 0 (a tree refutation of T₁[S^1024 0] has n = 1, k = 21, printed r = 0, and 1·e*(0, 231) = 231 < 1024). What
replaces it is n·W_R(k) ≥ val(θ) with R the ε-rank of the critical F-terms (Q3a item 3; a paper proof in
`reviews/astra-parikh-1971.md` §3, not extracted from T₁ derivations in Lean, see Q3b). For cut-free derivations in
Sazonov's FEAS, largest term ≥ 2^1024 leaves (Q4b; false once cuts on bounded existentials are allowed, Q4e). As
read in the sources: Nelson 18.1: a proof of φ(b), b ≥ 2_μ, with ∃-rank τ has at least 2_(μ−2τ−3) formulas; Orevkov
Theorem 1: without quantifier cuts, height ≥ 2·2_k + 1; Pudlák 1998 Theorem 5.2.3: I(E^n(0)) needs ≥ 2_n lines
cut-free.

**Q1b.** Is L_symbols(2_h), with formulas written as trees, exponential in h for *every* refutation, or only for the
relativisation I_{k+1}(x) := ∀y(I_k(y) → I_k(y + 2^x)), in which I_k occurs twice? A relativisation in which the
previous cut occurs once would make it linear. With ↔ or ∧ in the language and a definable pairing one occurrence
suffices in principle (replace the two occurrences by one under an extra quantifier over a flag); write it and count.
This decides whether "symbols" separates 2^1024 from a tower.

**Q1c.** Does Parikh's 2.2a hold with proofs as DAGs and n counted as *distinct* instances? In the artifact's short
refutations n = 1 in both readings, so the question is about k: tree-form k is 3002 for θ = 2^1000 at one cut level
while the DAG has 2046 lines in total.

## Q2. The shortest known contradiction in each formulation

Collected. None is known to be minimal.

| formulation | bound refuted | size | source |
|---|---|---|---|
| T₁ over {0,S,+,2^x}, minimal ND, DAG lines | 2^1024 | 124 lines, 2494 symbols | `artifact/` |
| same | 2^1000 written as 2^(S^1000 0) | 2046 lines | `artifact/` |
| F(0), successor, downward closure, ¬F(m̄); Fitch lines | any m | ≤ 6⌈log₂ m⌉ + 6 | Dean 2018 pp. 310–313 after Boolos (`44`) |
| same, tower-sized terms | 2_k | "under 300 steps" | Dean after Solovay (`44`) |
| Orevkov's C_k (relational x + 2^y = z, one cut) | 2_k | t ≤ 41k + 7 sequents | Orevkov 1982 Thm 2 (`33`) |
| Nelson's Q-based φ, Hilbert lines | 2_5 = 2^65536 | 16 squarings using φ³ | Nelson 1986 p. 75 (`30`) |
| Q, size in symbols, binary numerals | n | O((log n)²) | Pudlák 1998 Lemma 6.3.3 (`36`) |
| sequent T_F with an F:times rule | 2^(2^(2^n)) | ≤ 10n + 7 lines | Carbone 2000 p. 2058 (`34`) |
| LK, soritical A, cut depth ≤ md, strong inferences | 2^100 steps of tolerance | about 400 | Magidor 2012 pp. 479–480 (`42`) |
| Sazonov's T (R for x + 2^y = z) | E₁₀₀₀(0): 2_1000 exists | "a quarter of a page" as a schema; N₁₀₀₀ written out has > 2^1000 symbols | Sazonov 1995 pp. 36–37 (`11`) |
| FEAS + a symbol for doubling, normal | 2^1024 | term size ≈ 1000 | Sazonov Fact 3, "left to the reader" (`11`) |
| FEAS, normal | 2^1024 | a term of ≥ 2^1024 symbols | Sazonov Metatheorem (`11`) |

**Q2a.** Minimal DAG-line refutation of T₁[θ] for small θ, by exhaustive search or SAT over bounded derivations, in the
artifact's calculus: θ = S^n 0 for n ≤ 8, θ = 2^(S^n 0) for n ≤ 4. Is 2n + 4 minimal for the numeral? At what n does
a cut first beat the direct chain? (Direct 2^n: 13·2^n + 7; one level: 2n + 46; they cross at n = 2.)
*Status (`APPARENT.md` §3, `kernel/src/search.rs`, GPT-6.2 Astra; outputs in `replay/search-*.txt`):* A bounded search
over proofs in the six rules `Ax, Hyp, →I, ∀I, →E, ∀E` (no `∧, ∨, ∃, ↔, ⊥E, ⊥c`) reports, with axioms `{Zero0, Step0,
NotTheta}`: no refutation of `T₁[S^n 0]` in fewer than `2n + 4` DAG lines for `1 ≤ n ≤ 7` (`60,180,083` states at
`n = 7`, `0` unresolved; `3` lines at `n = 0`), and none in fewer than `3n + 3` tree lines for `0 ≤ n ≤ 4`; the direct
chain attains both, and at `n = 8` a two-step lemma gives `19 < 20` DAG lines. With all eight axioms, in the same six
rules: `sym_lines` minima `7` (`n = 0`) and `24` (`n = 1`), and minima `23` and `60` for the length of the canonical
`FNP1` encoding (the verifier accepts a 12-byte stream at `n = 0`, so these are not minima over accepted streams).
The exhaustion is a computation by `search.rs`; its completeness argument is in comments, not machine-checked, and
whether the six omitted rules shorten any of these refutations is not settled. So the question as asked (the
artifact's calculus, which has those rules) is answered only for the implication/universal fragment.

**Q2b.** Put the six constructions above into one calculus and one measure. They are the same idea (a definable cut
closed under a faster operation) but the constants 41, 57, 6 and "16 squarings" are not comparable as they stand.

**Q2c.** Sazonov's Fact 3 in full: the normal derivation of ⊥ in FEAS + ∀x(f(x) = x + x), its length and its term
size under a stated symbol count.

## Q3. Parikh's theorem, exactly

**Q3a (three defects in the printed Theorem 2.2a/2.2b, checked on scans of pp. 499–501).**
1. *At k = 0:* Theorem 2.2a as printed gives m > n·e*(0, 0) = 0, refuted by the direct chain (k = 0, r = 0, n = m).
   Repair: replace ½k(k+1) by max(1, ½k(k+1)).
2. *At k > 0 with quantifier-free matrix A(x):* Definition 2.3 defines r(P) as "the largest number of quantifiers
   occurring in any formula A above" (in A(t) → ∃xA(x)), whereas p. 500 line 20 uses r as the Hilbert–Bernays rank of
   the critical ε-term εx A⁺(x), which is at least 1 whenever k ≥ 1. With A(x) quantifier-free, Definition 2.3 gives
   r = 0 while ε-elimination still needs one round. `artifact/feas.py`'s `refute_boolos_chain` exhibits a valid closed
   tree-form refutation of T₁[S^1024 0] with n = 1, k = 21, and r₀ = 0, where 1·e*(0, 231) = 231 < 1024 violates the
   printed bound; counting the bound quantifier itself gives r = 1 and 1·e*(1, 231) = 2^231 ≥ 1024.
3. *In the ε-elimination recurrence on p. 501:* eliminating e₁ (b₁ critical formulas) leaves each eᵢ (i > 1) of the
   same rank r with up to bᵢ' = (b₁ + 1)bᵢ critical formulas (p. 501 line 4), so eliminating e₂ multiplies branches by
   b₂' + 1 = (b₁ + 1)b₂ + 1 rather than b₂ + 1. For b₁ = … = b_b = 1 the branch factor is Sylvester's product
   2, 6, 42, 1806, 3263442, … (already 1806 > 2^10 = 1024 at b = 4, growing like c^(2^b) ≤ 2^(2^b)), and across R ≥ 2
   occupied critical ranks each round acts on the inflated critical count k₁ from the previous round rather than the
   original k, giving a valid sufficient upper bound W_R(k) of tower height 2R (matching Nelson 18.1's 2τ and Buss
   2.4.2's 2d + 2; GPT-6.2 Astra, `reviews/astra-parikh-1971.md` §3). At actual critical rank R = 1, Astra (§4, prose
   construction) proves double-exponential growth in k is genuinely attainable (m = 2^(2^20) > 2^H(102) at n = 1,
   k ≤ 102) using uncharged propositional width, while whether a single tower indexed by the larger syntactic bound
   r = 1 + max #Q(A) holds remains open. In Theorem 2.2b (p. 501 bottom), A_i = [e*(2, i), e*(2, i+1)) has A₀ = [2, 4),
   so the witness cut must be x < e*(2, i) rather than ∃j < i (x ∈ A_j) (which omits 0 and 1, falsifying F(0)).

**Q3b.** Mechanise the repaired Theorem 2.2a (with its true ε-elimination bound) and test whether any derivation in T₁
can actually violate the printed n·e*(r, ½k(k+1)) once k = 0 and r ≥ 1 (item 2) are fixed, or whether Sylvester's
double-exponential blow-up is an artifact of sequential grade elimination.
*Status (`LEAN.md` §3, `lean/Feasnum/Parikh.lean`, GPT-6.2 Astra):* Open in both halves; what exists is the counting
core. In Lean 4.36.0 (`Init` only), `parikh_22a` and `parikh_22b` take a numerical `Elimination r k n xs.length` trace
as a hypothesis (a ledger of witness groups and leaf inequalities) and conclude, when `n · W r k < m`, that some
`c < m` is a successor cut for the listed values. They do not take a `T₁` derivation: the translation of a proof into
such a trace (ε-substitution, deskolemisation) is not formalised, so the theorems neither mechanise 2.2a for
derivations nor test whether a `T₁` derivation violates the printed bound. Their content is a pigeonhole
(`missed_point`: `n·W` charged values miss a point below `m`) plus `0 ≤ c` and transitivity of `≤`.
`ground_conservation_22a/b` are not proof-theoretic conservation: the premise is semantic, `∀ F, F 0 → ¬F m → … → P`,
and the proof instantiates it at `F := (· ≤ c)`; no derivation of `P` in the old theory is constructed.
`interval_countermodel` repairs the 2.2b cut (`x < 2^(2^i)`), `sylvester_four` is `1806 > 2^10` by evaluation, and the
`#tooth` `rank_zero_witness` records `128 > 120` with quantifier-free matrices. In prose
(`reviews/astra-parikh-1971.md` §4), double-exponential growth at actual critical rank `R = 1` is argued
(`M = 2^(2^20)` at `n = 1, k ≤ 102`); the single-tower conjecture indexed by `r = 1 + max #Q(A)` is open.

**Q3c.** How sharp is the tower in r? Parikh allows height r. The artifact reaches height h with
r = 2^(h+1) − 2, because r counts every quantifier in the instantiated formula and I_h has 2^h − 1 of them. So between
"r ≥ h − O(log* k)" (necessary) and "r ≤ 2^(h+1)" (sufficient) there is an exponential gap. Nelson's ∃-rank bound
(μ − 2τ − 3) suggests about h/2 alternations suffice. Find a refutation of T₁[2_h] with r = O(h) or prove
r ≥ 2^(εh).

**Q3d.** "The proof will hold—with amendments—if the dual axioms and rule for ∀ are included" (p. 499). State the
amendments: the definition of k and r for ∀-instances and the resulting bound.

**Q3e.** Theorem 2.2a's conclusion T ⊢ B is obtained through T ⊢ ⋁_{n<m} ⋀_i t_i ≠ n̄, a proof of length about m.
Is there a T-proof of B of size polynomial in |P|? If not in general, the theorem converts a feasible T₁-proof into an
infeasible T-proof, and "T₁ gives correct results for all proofs of reasonable length" is true but not feasibly
witnessed.

**Q3f.** Theorem 1.4: construct the term t explicitly (Parikh: "complexity somewhere between 10 and 100") and state
the theorem with a number of symbols in a fixed encoding of ZF.

## Q4. Sazonov's Metatheorem, exactly

**Q4a.** Fix FEAS₀: a finite list of closed universal sentences in {0, 1, +, ⌊log₂⌋, ≤, <} sufficient for Facts 4
and 5. The paper lists four and says "we will assume that this collection contains the feasibly true universal formulas
that we need".

**Q4b.** Mechanise: every normal classical natural deduction of ⊥ from FEAS contains a term of at least 2^1024
symbols. Ingredients: the Herbrand form on p. 40 (stated without proof), val(t) ≤ |t|. Is the exact threshold 2^1024,
2^1024 − 1, or does the symbol-count convention move it?

**Q4c.** Enter Fact 4 (nine normal derivations) and Fact 5 (the 1024-step chain) and report term size and length. The
paper's remark that "even M(50) will be never 'normally' proved" is a lower-bound claim on normal derivations of M(n̄):
prove term size or length ≥ 2^n.

**Q4d.** The unproved half of (1) on p. 46: does Γ ⊢⁰_f A imply Γ ⊢ⁿ_f A with the same term size? Requires a
definition of ⊥_c-conversions for NK′ (footnote 11: "to be defined appropriately").

**Q4e.** §6's liberalisation, "cut formulas must contain only bounded quantifiers; bounded induction may be allowed":
what is the bound on the Main Axiom then? Parikh's Theorem 4.4 and the IΔ₀ literature suggest numbers stay polynomial
in the terms present, but Sazonov gives no theorem.
*Status (`LEAN.md` §2, `lean/Feasnum/Sazonov.lean`, `reviews/grok-sazonov-1995.md`, `reviews/sazonov/`):*
- `Q4a`: a 14-sentence `FEAS₀` is pinned and `feas0_nat_sound` proves each sentence true in ℕ.
- `Q4b`: mechanised for **cut-free one-sided LK only**. `feas_metatheorem (d : FromFEAS false .bot)` gives `≥ 2^1024`
  leaves, `≥ 2^1025 + 1` AST nodes and `≥ 4·2^1024 + 3` infix symbols in some term of `d`; `false` switches the cut
  rule off. The statement asked for, every normal classical natural deduction, is not in Lean: the translation from
  natural deduction and the `NK′` normalisation are the paper arguments of `reviews/grok-sazonov-1995.md` §§4, 6.
  The theorem is a lower bound; the derivation that attains it is checked by the Python suite, not by Lean. The
  threshold is exactly `2^1024` under leaf count and moves to the other two values under the other two conventions.
- `Q4c`: `m_numeral_lower_bound` (`≥ 2^n` leaves for `M(ν(n))`, `n ≤ 1024`, same cut-free LK), four Fact 4 proofs
  inhabited in Lean, and `Teeth.cutFive`, which proves `M(ν(5))` with largest term `11 < 32` leaves once `Cut` is on.
  Grok's Python suite checks Facts 3, 4 and 5 as normal natural deductions (`replay/check_feas.txt`).
- `Q4d`: paper argument only (review §6).
- `Q4e`: the bound does not survive the liberalisation as stated. With cuts on bounded existentials whose bound may
  mention an earlier eigenvariable, 1,024 detours `∃v (v ≤ a + a ∧ Q_{i+1}(v))` refute the Main Axiom in a derivation
  of `16,505` nodes whose largest term has **1,026** leaves (GPT-6.2 Astra, `reviews/sazonov/bounded_cuts.py`).
  Requiring closed, fully written bounds does not restore it: one such cut followed by `d` doublings of its
  eigenvariable leaves a largest term of `max(2^(1024−d), 2^d)` leaves, `2^1023` at `d = 1` (Devin) and `2^512` at
  `d = 512` (`reviews/sazonov/closed_bound_cut.py`, executed at cutoffs 2 to 5, a schema at cutoff 10). What does
  restore `2^1024` is a size condition, not a syntactic one: the leaf budget must hold for every term **after each
  cut eigenvariable is replaced by its witness**, everywhere it occurs (later bounds, matrices, arithmetic and Main
  Axiom instances). That is the cut-free bound applied to the normal form (review §7, paper argument). No bound is
  proved for closed-bound cuts beyond these constructions, and nothing for bounded induction.

## Q5. Dragalin 1985 and Orevkov 1990: the three "short proof" theorems compared

Primary text status:
- **Dragalin 1985 (`23`):** pp. 58–59 read in full from the scan (formulation of T_m Q with nested predicates
  𝒟₀ … 𝒟_{p−1}, closure family Q, majorant I and iterate M(u, n) = I^u(n)). Pp. 60–79 were not obtained; the main
  theorem is known here from zbMATH Zbl 0604.03019: for a tree-form deduction π with v(π) formula occurrences, if
  m_{i+1} > M(Exp₄(39·v(π)), m_i) (for Q = ∅: m_{i+1} − m_i > Exp₄(39·v(π)), a base-4 tower of height 39·v(π)), then
  any 𝒟-free conclusion A has a T-deduction.
- **Orevkov 1990 (`24`):** pp. 242–243 read in full from the scan, which include the complete statement of T_θ (over
  {0, ′, +, ·}, F closed under ′, +, · and <), the measure l_F[D] (number of *distinct* formulas containing F in a
  linear/DAG Hilbert derivation D), **Theorem 1** (p. 243: if A is F-free, n = l_F[D], and T ⊢ 2^{2n+9}_{3n+4} < θ,
  then T ⊢ A), and Lemmas 1–2 (eliminating F-cuts to F-height ≤ 2^{2n+9}_{3n+1}, then permuting to F-regular form).
  Pp. 244–245 (end of Lemma 3 and the second result with fixed-height tower) are known only through Sazonov's review
  Zbl 0738.03024.

None of the three theorems (Parikh 1971, Dragalin 1985, Orevkov 1990) subsumes another:
- **Parikh 2.2a/b** charges tree occurrences n of F-closure axioms and k of F-quantifier axioms, with tower height
  governed by the quantifier complexity r of F-formulas; F-free steps are free, and when r is fixed (e.g. r = 0 or 1)
  the bound is polynomial or low-exponential in proof length even for huge trees.
- **Dragalin 1985** drops all dependence on formula complexity r, at the cost of a tower of height 39·v(π) in *all*
  tree formula occurrences (including F-free arithmetic).
- **Orevkov 1990 Theorem 1** drops both formula complexity r and F-free lines, and works on linear/DAG derivations
  (counting each distinct F-formula once), with tower height 3·l_F[D] + 4.
- **At θ = 2^1000:** Dragalin's and Orevkov's bounds say nothing at all—already at v(π) = 1, Exp₄(39) ≫ 2^1000, and at
  l_F = 0, 2^9_4 = 2^(2^(2^512)) ≫ 2^1000. Only a calculus that bounds r (or forbids cut, as in Sazonov) speaks to
  2^1000.

**Q5a.** Put the three bounds on one axis against concrete derivations: for a refutation with N DAG lines (or tree
nodes), measure (n, k, r), v(π), and l_F[D] simultaneously, and determine how tight Orevkov's 3·l_F + 4 tower height is
against the single-occurrence Solovay refutation of T₁[2_h].

## Q6. The ZF argument, step by step

Assembled from 1961 (`03`), Geiser's 1975 review (`08`), and 1970 pp. 42–43 (`05`). l is a bound on the number of
formulas in an alleged contradiction.

1. Con(ZF⁻) ⇒ Con(ZF), ZF⁻ without extensionality. Asserted. Kreisel cites Scott 1961; Gandy 1956 is in the 1960
   bibliography.
2. Con(ZF_i⁻) ⇒ Con(ZF⁻) by negative translation with stable = and ∈. Asserted; 1960 Theorems 1.51–1.52 carry out a
   version (`02`).
3. Fix a long series N (1961: closed under 2^n iterated N times, "Trad"; 1970: closed under "superpower"; Geiser:
   closed under every partial recursive function whose program has a code in N) and l ∈ N.
4. Build a short unending series K inside a finite stock of atoms a₀ … a_{n_l}, with a_i = {α_i} when α_i is in K and
   a_i empty otherwise. 1961: n_l = 10¹²·2^(l₀+k), k ≤ 50. 1970: l urelements and K closed under + 2^(2^l).
5. D^l := hereditarily finite sets over the atoms. Infinity is witnessed by the set of all atoms.
6. S^l: intuitionistic logic, true atomic sentences of (K, D^l), Carnap's rule, modus ponens with an identification
   premise; proofs are trees with arrows.
7. **Lemma 1.** A tree satisfying conditions C has a soul (a semantical analysis in (K, D^l)).
8. **Lemma 2.** A ZF_i theorem with a proof of ≤ l formulas has an S^l proof satisfying C.
9. **Lemma 3.** α = p(α) has no proof with soul.
10. Hence no contradiction of ≤ l formulas, for every l in N.

Where it needs something unstated, by the author's own word: verifying condition III ("une lacune que je comble plutôt
par l'intuition", 1961 p. 218); 3.1521 and 3.1552 in 1960 (`02`), the second of which he identifies with Con of the
metatheory; (Ext) and Replacement in 1981 (`06`); and the passage from "for every l" to consistency, which 1981 p. 292
says is the one derivation that needs a "dangerous C-cycle".

**Q6a.** Conditions C were never published as a list. Reconstruct a C for which Lemma 1 is provable, from 1961's
clauses A–L and 1981's "no dangerous C-cycle", and test it on real derivations.

**Q6b.** With N := ℕ and everything read classically, is the conjunction of Lemmas 1–3 for ZF provable in PA? By
Gödel II it is not provable in ZF if it implies Con(ZF). So for a classical reading either Lemma 2 fails for some
ZF-proof, or the implication from Lemmas 1–3 to Con(ZF) fails, or a reflection principle is used. Find which. The
1981 text, read literally, proves Lemmas 1–3 only for fragments (wdc, BSR, ed) in which the offending derivations are
excluded, and says both incompleteness theorems are provable in those fragments.

**Q6c (decidable per instance).** Kreisel–Ehrenfeucht's form: for a ZF derivation d in the ε-calculus with l lines,
the least size g(d) of a hereditarily finite assignment making every line true. They say 2^(l+50) "does not seem
plausible" as a bound. Compute g for actual derivations (start with the proofs of the first hundred theorems of a
ZF development) and for adversarial ones.

**Q6d.** 1970 p. 36: "from l arrows of the form x → t where t is another variable y or y′ one cannot obtain an arrow
x → r where r contains more than 2^(2^l) strokes". Under the closure of 1961 condition II (sets F_p, G_p, H_p), is
2^(2^l) right, is it attained, and for which l? Brute force settles l ≤ 4.

**Q6e.** 1961's finite structure can be built: atoms a₀ … a_m, the first j singletons of numerals, the rest empty,
HF sets over them to rank ρ. For which (m, j, ρ) and which bound on quantifier depth does each ZF⁻ axiom instance
evaluate to true? This is a finite computation and gives the actual trade-off his l = 2^(l₀+k) stands in for.
*Status (`ZF.md`, `kernel/src/zf_checks.rs`, GPT-6.2 Astra):* `zf_checks.rs` implements `F(D_l, K_l)` clauses B, C, E–H,
Condition II `F_p, G_p, H_p` (`Q6d` sharp `2^l − 1` stroke bound verified at `1, 3, 7, 15, 31`), `wdc` and `--ed` range
solving, and finite `(K_j, D_ρ)` truth evaluation (`Q6e` exact criteria proved), checking positive derivations of
singleton/Kuratowski pair projections (with distinct coextensive empty seeds), pure `{∈, =, [·], +}` enumeration of the
union of two pairs `{a1, a2} ∪ {b1, b2}` (a fixed four-element example, not a construction for arbitrary finite sets;
`438` lines, `19,712` collation ticks, `Q7`), bounded Power+Separation, term-witnessed Replacement, and graded
Infinity (`Q6a`).

## Q7. His reduction of consistency to a length lower bound

1961 pp. 201–202: Con(ZF⁻) follows if the lengths (formula occurrences) of proofs, in ZF⁻ without infinity, of "C_l is
finite", C_l = {a₁, …, a_l}, grow without bound; and he claims growth at least lg₂ l − 40.

**Q7a.** State and prove the reduction with the cost of forming C_l accounted for (l pairings and unions cost l lines
unless C_l is a term).

**Q7b.** This has the form of Kreisel's conjecture ("if A(n̄) is provable in k steps for every n then ∀xA(x) is
provable"), for set theory without infinity and the family Fin(C_l), in the contrapositive. The connection is an
observation of this repository, not found in the sources read. Which of the known cases of Kreisel's conjecture
(they depend on the language and on how terms are counted) covers this family? If one does, Esenin-Volpin's "il
suffit" yields a relative consistency statement by standard means, and Gödel II then says that case cannot be proved
in the theory itself.

**Q7c.** The true growth rate, assuming Con(ZF): Θ(l), Θ(log l), or something else, in lines. A binary-tree
argument (finite ∪ finite is finite) gives O(l) lines; whether the family has O(log l) or bounded-line proofs is the
content.

## Q8. Kreisel's three failures as a conformance suite

Kreisel 1967 (`08`): with ⊢_n for "provable by a proof of length ≤ n", (i) identity is not transitive, (ii) ⊢_n A and
⊢_n A ⊃ B without ⊢_n B, though ⊢_n A ⊃ ((A ⊃ B) ⊃ B) for all n above a constant, (iii) extensionality fails.
**Q8a.** For a fixed kernel and measure, exhibit the least n and concrete A, B, t, s, u for each. **Q8b.** Characterise
the n at which ⊢_n is closed under detachment for conclusions of size ≤ s: it is so iff n ≥ some f(s); compute f.
*Status (`kernel/src/derivations.rs` Suite D, `reviews/kimi-q2-q8.md`, `reviews/astra-wave2-critique.md` §5):* `Q8a`
globally minimal `1`-line axiom thresholds are verified in `kernel/`. On `Q8b`, Astra proves single-budget closure at `n`
lines is **non-monotone** (vacuously closed at `0`, fails at `1`, atomic pair fits at `3`) and even at `n = 3` fails for
implicational conclusions (`A, A → B` with `B = B_3, U = B_4` gives `B` in `3` lines and `B → (U → B)` in `3` lines, while
`U → B` requires `4` lines); two-budget composition of `≤ n`-line DAG proofs takes `≤ 2n + 1` lines.

## Q9. What "feasible" could mean for a proof kernel

**Q9a. The judgement.** Candidates: (1) T ⊢[N] A, N bytes of a DAG stream; (2) Γ ⊢ⁿ[s] A, normal with term size s;
(3) Γ ⊢ A with identifications as premises and a tick count; (4) a sequent with multiplicities on hypotheses;
(5) d ⊨[M, v], a derivation with a finite model. See `DESIGNS.md`. For each: is the set {A : ⊢[N] A} decidable, and
at what cost? For (1) with symbol count it is finite and decidable by enumeration; for a line count it is undecidable
("provable in ≤ n steps" is undecidable: Pudlák 1998 Theorem 4.3.5 after Buss, `36`).

**Q9b. Is cut free?** Four price lists: free (1); absent (2); the size of the cut formula plus the closure of the
substitution arrows it activates (3); free but contraction is charged (4). For each price list, compute the cost of
the artifact's refutations of 2^1024 and of a tower of height 16. For (3) this needs the arrow closure of 1961
condition II, which nobody has computed for any derivation.
*Status (`APPARENT.md` §§1–2, `MSPT.md`, `LEAN.md`, GPT-6.2 Astra):* Computed for the first time in `apparent.rs`: on the
124-line refutation of `2^1024`, timely part-by-part collation costs **14 ticks** at the final contradiction (`618` `IdCert`s
total) and literal 1961 `F_p, G_p, H_p` produces **151** distinct arrow texts on the DAG (**300** on the tree, max token
length **28**, `6,880` total ticks), so **syntactic collation and arrow count alone leave the contradiction real and cheap**—what
blocks it is **Condition I/II partial-term designation + arrow-graded ranges (`MSPT`)**, where `T₁`'s analogue has sound
finite models (`short_consistent` in `lean/Feasnum/Graded.lean`).

**Q9c. The kernel's own consistency.** Pudlák 1986 (`32`): for A ⊇ Q, no proof of Con_A(n̄) of length n^ε
(Theorem 3.1), and for sequential schematically axiomatised A a proof of length p(n) (Theorem 5.5); ε and p are not
computed. For a concrete verifier and encoding compute p's degree. If it is c, budget N^c certifies Con[N].
Whether the lower bound holds with lines instead of symbols is open (Pudlák p. 166), and his Problems 1 and 2 (p. 193)
would each separate NP from coNP if answered negatively.

**Q9d. Derivability conditions under a budget.** For each judgement in Q9a, which of D1 (⊢A ⇒ ⊢Prov(⌜A⌝)), D2
(Prov distributes over →), D3 hold, with what increase in budget? Parikh's Theorem 1.2: a proof of A of length n
gives a proof of P(A) of length f(n), f primitive recursive; and 1.3: no primitive recursive bound the other way.
Sazonov: Gödel's argument "does not work for formalisms without modus ponens". Esenin-Volpin 1995 (`07`): the
identification of the Gödel sentence with its own mention is the step he refuses.

**Q9e.** Parikh's open question (pp. 506–507): a model N* of PA and a cut A closed under + and · such that A contains
(the code of) a proof of Con(PA) and no proof of 0 = 1. Status in the literature not established in this pass.

**Q9f. Abbreviation.** Sazonov allows abbreviations of formulas and proofs and forbids them for terms. The artifact
shows what is at stake: at tower height 16, 886 lines against 3.1·10⁷ symbols. Give a costed abbreviation rule
(cost on definition, on each unfolding, or on each comparison) under which L(2^1024) is infeasible and ordinary
proofs are not.

## Q10. Small checks the reading turned up

Each is a claim in a paper that looked wrong or unsupported to the reader who wrote the note. Each is a few lines of
work to confirm or retract.

- Esenin-Volpin 1959 p. 231: axiom 4 of S as printed has the functionality conjunct twice and no injectivity (`01`).
- Esenin-Volpin 1959 Примечание 1 derives ex falso (8^I) from 8^II, undoing the restriction announced in §2 (`01`).
- Esenin-Volpin 1970 p. 38: "contains k but not k + 2. Then K₀ does not contain 2^k" fails for k ≤ 2 (`05`).
- Mannucci–Cherubin 2006: their worked example reaches 2^1000 at modus-ponens height about 1000, so it is not
  feasibly consistent under their own policy; the completeness proof does not go through (`47`).
- Magidor 2012 Appendix II: the leaf case of the lemma fails if equality congruence sequents for A are allowed (`42`).
- Van Bendegem 1994 Theorem 3 is ill-defined for formulas with variables; ∃x(Sx = x) is a counterexample under one
  reading (`46`).
- Carbone 2000 Example 4.1: the end-sequent term has about 2^(2^n) symbols and the cut-free comparison looks off by
  one exponential (`34`).
- Dean 2018 p. 312: 39·1000 printed as 3900; a typing error in R_C, p. 341 (`44`).
- Gaifman 2010: soundness and completeness of TCL are stated and proved nowhere in the paper (`43`).

## Q11. Texts

- Where the late manuscripts are: the "finitary consistency proofs" of 1979–1988 for ZF with inaccessibles and for
  Specker's T, and the 1990s "contradiction in arithmetic" (`07`).
- The "extensive report … expected to appear in 1972" in English that Geiser mentions; the 1969 VINITI deposit cited
  in 1981 as [4] (`06`).
- Mendelson's Zentralblatt review of the 1960 paper, in full.
- Dragalin 1985 pp. 60–79 and Orevkov 1990 pp. 244–245; Gavrilenko 1984 (Doklady 276, 18–22), cited by Pudlák as
  a third feasibility theory.
- Solovay's 1976 letter beyond the cut-shortening passage.
