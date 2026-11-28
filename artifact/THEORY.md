# The theories, as axioms

Three theories are written here exactly as their authors give them, then the fragment that `feas.py` checks.

## Parikh's T₁ and T₂ (JSL 36, 1971, Definition 2.2 and Theorem 2.2b, pp. 499, 501)

Base T ⊇ PA⁺: Peano arithmetic with a function symbol and defining equations for every primitive recursive function,
induction for formulas of that language only. New unary predicate F. θ a fixed closed primitive recursive term,
m = val(θ).

    (i)    F(0)
    (ii)   F(x) → F(S(x))
    (iii)  x = y → (F(x) → F(y))
    (iv)   F(x) ∧ y < x → F(y)
    (v)    ¬F(θ)
    (vi)   F(x) ∧ F(y) → F(x + y)        T₂ only
    (vii)  F(x) ∧ F(y) → F(x · y)        T₂ only

Logic: propositional calculus and equality; quantifier axioms A(t) → ∃xA(x); rule of existential generalisation.
Proofs in tree form. Counters: n = occurrences of (ii) (in T₂: of (ii), (vi), (vii)); k = quantifier axioms whose A
contains F; r = largest number of quantifiers in such an A.

    Theorem 2.2a.  If P proves closed F-free B in T₁ and m > n · e*(r, ½k(k+1)), then T ⊢ B.
    Theorem 2.2b.  If P proves closed F-free B in T₂ and m > e*(2, e*(r, ½k(k+1)) · n), then T ⊢ B.
    e*(0, a) = a,  e*(j+1, a) = 2^(e*(j, a)).

As printed, 2.2a has three defects when checked against the scan of pp. 499–501:
1. At k = 0 it gives m > n·e*(0, 0) = 0, refuted by the direct refutation (k = 0, n = m, B = ⊥); read max(1, ½k(k+1)).
2. Definition 2.3 defines r(P) as the number of quantifiers in A (inside A(t) → ∃xA(x)), whereas p. 500 uses r as the
   Hilbert–Bernays rank of εx A⁺(x), which is at least 1 whenever k ≥ 1. When A(x) is quantifier-free, Definition 2.3
   gives r = 0 while one round of ε-elimination is still required: `refute_boolos_chain` in `feas.py` refutes
   T₁[S^1024 0] in tree form with n = 1, k = 21, and r₀ = 0, where 1·e*(0, 231) = 231 < 1024. Counting the bound
   quantifier itself (`r = 1 + body.nq` at ∀E) gives r = 1 and 2^231 ≥ 1024.
3. On p. 501, eliminating e₁ multiplies the critical formulas of e₂ by (b₁ + 1), so eliminating e₂ multiplies branches
   by (b₁ + 1)b₂ + 1 rather than (b₂ + 1) (giving Sylvester's product 2, 6, 42, 1806 > 2^10 at b = 4), and iterating
   across r ≥ 2 ranks composes the single-rank blow-up r times (giving tower height 2r rather than r). In 2.2b, the
   witness cut must be x < e*(2, i) rather than ∃j < i (x ∈ A_j), since A₀ = [2, 4) omits 0 and 1.

## Sazonov's T and FEAS (LNCS 960, 1995, §3 p. 36 and §4 p. 42)

T: one function symbol s, one ternary predicate R (R(x,y,z) read x + 2^y = z), no induction.

    R(x, 0, sx)
    R(x, y, z) & R(z, y, v) ⇒ R(x, sy, v)

    E₀(x) := x = x      E_{i+1}(x) := ∃y (E_i(y) & R(0, x, y))
    N₀(x) := x = x      N_{i+1}(x) := ∀y (N_i(y) ⇒ ∃z (N_i(z) & R(y, x, z)))
    Theorem.  T ⊢ E₁₀₀₀(0).

FEAS: symbols 0, 1, +, ⌊log₂ ·⌋, ≤. FEAS₀ is "a collection of closed universal formulas … which are feasibly true",
of which the paper lists

    ∀x (x ≠ x + 1 ≠ 0)
    ∀x ∀y≠0 (x ≤ log₂ y ⇒ x + 1 ≤ log₂ (y + y))
    log₂ 1 = 0
    log₂ 0 = 0

    Main Axiom:   ∀y (log₂ log₂ y < 10)
    M(x) := ∃y≠0 (x ≤ log₂ y)        S(x) := ∃y (x ≤ log₂ log₂ y)

Logic: classical natural deduction (Prawitz), ¬A := A ⇒ ⊥, normal derivations only, term size = the largest number of
symbols in a term occurrence.

    Metatheorem.  Every normal proof of ⊥ in FEAS contains a term with ≥ 2^1024 symbols.
    Fact 4.  S(0), ¬S(10), ∃x(S(x) & ¬S(x+1)), M(0), ¬M(1024), ∀x(M(x) ⇒ M(x+1)), … have normal proofs of feasible term size.
    Fact 5.  So does ¬∀x(M(x) ⇒ M(x+1)).

FEAS₀ is not a closed list in the paper. Entering FEAS needs a decision on that list and on < (the Main Axiom uses <,
the signature has ≤). Not done here.

## What `feas.py` checks: T₁[θ] over {0, S, +, 2^x}

Logic: minimal first-order logic with →, ∀, ⊥ (¬A := A → ⊥), natural deduction, six rules: assume, axiom, →I, →E,
∀I, ∀E. No ex falso, no classical rule; none is needed for the refutation. Equality is a predicate with only the
axioms listed.

    Zero0     F(0)                                         Parikh (i)
    Step0     ∀x (F(x) → F(Sx))                            Parikh (ii)
    Cong0     ∀a ∀b (a = b → (F(a) → F(b)))                Parikh (iii)
    NotTheta  F(θ) → ⊥                                     Parikh (v)
    SuccExp0  ∀y  Sy = y + 2^0
    ExpStep   ∀y ∀x  (y + 2^x) + 2^x = y + 2^(Sx)
    ZeroAdd   ∀x  0 + x = x
    ExpCong   ∀a ∀b ∀y (a = b → y + 2^a = y + 2^b)

The last four are universal sentences true in ℕ and theorems of PA⁺ with fixed proofs; they stand in for Parikh's T.
(iv), downward closure, is not used and is omitted. F is closed under successor only: no closure under + or ·.
θ is `exp^h(S^n 0)`, value 2^2^…^n with h twos.

The relativisation used by `refute_cuts`:

    I₀(x)     := F(x)
    I_{k+1}(x) := ∀y_k (I_k(y_k) → I_k(y_k + 2^x))

with, for each level, four lemmas proved once and reused:

    Zero_k   I_k(0)
    Step_k   ∀u (I_k(u) → I_k(Su))
    Cong_k   ∀v ∀w (v = w → (I_k(v) → I_k(w)))
    Down_k   ∀u (I_{k+1}(u) → I_k(2^u))

Then Zero_h, n uses of Step_h give I_h(S^n 0); Down_{h−1}, …, Down_0 give F(exp^h(S^n 0)); NotTheta gives ⊥.
This is Solovay's shortening of cuts with the addition-closed and exponent steps merged into one definition, which
is possible because the exponent is taken at the base and F need not be closed under +.
