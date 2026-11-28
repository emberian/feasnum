import Init

/-!
# Transfer steps for the 1961 set-theoretic sketch

Objects are the events of the 1961 process `D_l` (p. 206): seeds `a_i`, bracket `[x]`,
kernel sum `x + z`, with membership clauses (1)-(3) and the 1981 degree `f` (p. 286).
The raw process is not normalized, so a degree layer of `D` is infinite (`x`, `x + x`, ...).
`layer m r` is the finite list of normalized words over `a_0..a_m` of bracket depth `≤ r`.

Contents, with the status of each statement once the names are removed.

* `incoming_identity`, `star_cut_iff`: where the two-sided proviso `u ≡_* v` of 1961 p. 201 is
  identity and where it is not. The first is the one-line fact `u ∈ {u}`.
* `q_gives_coext_replacement`: from the 1970/1981 symbol `q`, identity-Replacement, Union, Power
  and Separation one derives Replacement with uniqueness up to coextensionality. An elementary
  lemma of set theory without Extensionality, instance by instance.
* `Sim`, `sim_deg`, `sim_iff_ext`: the extensional quotient. Bisimulation on a well-founded
  structure is a textbook construction; the statement used here is that it preserves degree.
* `replacement_iff`, `fixed_cost_iff`, `T_graded_iff`, `cut_replacement_iff`: which Replacement
  instances have a collector at a given grade. The rank fact behind them: members have smaller
  degree, and finitely many objects of degree `< g` have a collector of degree `≤ g`.
* `raise_sat`, `topIs_sat`, `sp1_fails`, `exi_mono`, `uni_anti`, `ext_reduction`, `ca_ext_iff`:
  range extension and uniform shift on the numeral sort. `exi_mono`/`uni_anti` are the easy
  half of the Łoś-Tarski preservation theorem; `ext_reduction` and `ca_ext_iff` are arithmetic.
-/

namespace Feasnum.ZfTransfer

/-! ## The process `D_l` -/

inductive D where
  | seed : Nat → D
  | br : D → D
  | join : D → D → D

def deg : D → Nat
  | .seed _ => 0
  | .br x => deg x + 1
  | .join x y => max (deg x) (deg y)

/-- Clauses (2) and (3): `x ∈ [x]`, and membership distributes over the kernel sum. -/
def memD (a : D) : D → Prop
  | .seed _ => False
  | .br x => a = x
  | .join x y => memD a x ∨ memD a y

/-- Clause (1) with `j` arrived numerals: `α_i ∈ a_i` exactly when `1 ≤ i ≤ j`. -/
def memK (j n : Nat) : D → Prop
  | .seed i => n = i ∧ 1 ≤ i ∧ i ≤ j
  | .br _ => False
  | .join x y => memK j n x ∨ memK j n y

theorem deg_lt_of_mem {a x : D} (h : memD a x) : deg a < deg x := by
  induction x with
  | seed i => exact False.elim h
  | br x _ =>
    have e : a = x := h
    subst e
    show deg a < deg a + 1
    omega
  | join x y ihx ihy =>
    have h' : memD a x ∨ memD a y := h
    rcases h' with h' | h'
    · exact Nat.lt_of_lt_of_le (ihx h') (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ihy h') (Nat.le_max_right _ _)

theorem deg_pos_mem {x : D} (h : 0 < deg x) : ∃ a, memD a x ∧ deg a + 1 = deg x := by
  induction x with
  | seed i => exact absurd h (Nat.lt_irrefl 0)
  | br x _ => exact ⟨x, rfl, rfl⟩
  | join x y ihx ihy =>
    by_cases hxy : deg x ≤ deg y
    · have e : deg (D.join x y) = deg y := Nat.max_eq_right hxy
      obtain ⟨a, ha, hd⟩ := ihy (by rw [e] at h; exact h)
      exact ⟨a, Or.inr ha, by rw [e]; exact hd⟩
    · have e : deg (D.join x y) = deg x := Nat.max_eq_left (by omega)
      obtain ⟨a, ha, hd⟩ := ihx (by rw [e] at h; exact h)
      exact ⟨a, Or.inl ha, by rw [e]; exact hd⟩

def tower : Nat → D
  | 0 => .seed 0
  | n+1 => .br (tower n)

theorem deg_tower (n : Nat) : deg (tower n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => show deg (tower n) + 1 = n + 1; rw [ih]

/-! ## The two-sided proviso of 1961 -/

abbrev Coext (j : Nat) (u v : D) : Prop :=
  (∀ a, memD a u ↔ memD a v) ∧ (∀ n, memK j n u ↔ memK j n v)

/-- Same incoming memberships, tested against sets of degree at most `ρ`. -/
abbrev SameIn (ρ : Nat) (u v : D) : Prop := ∀ w, deg w ≤ ρ → (memD u w ↔ memD v w)

/-- `u ≡_* v` with every quantifier restricted to the cut of degree `ρ`. -/
abbrev Star (j ρ : Nat) (u v : D) : Prop := Coext j u v ∧ SameIn ρ u v

/-- In the unbounded process the second conjunct of `≡_*` alone is identity. -/
theorem incoming_identity_full {u v : D} (h : ∀ w, memD u w ↔ memD v w) : u = v := by
  have e : v = u := (h (.br u)).1 rfl
  exact e.symm

/-- In a cut, `≡_*` is identity below the top degree and coextensionality at the top degree. -/
theorem star_cut_iff {j ρ : Nat} {u v : D} (hu : deg u ≤ ρ) (hv : deg v ≤ ρ) :
    Star j ρ u v ↔ u = v ∨ (deg u = ρ ∧ deg v = ρ ∧ Coext j u v) := by
  constructor
  · intro ⟨hc, hs⟩
    by_cases h1 : deg u < ρ
    · left
      have e : v = u := (hs (.br u) (by show deg u + 1 ≤ ρ; omega)).1 rfl
      exact e.symm
    · by_cases h2 : deg v < ρ
      · left
        have e : u = v := (hs (.br v) (by show deg v + 1 ≤ ρ; omega)).2 rfl
        exact e
      · right
        exact ⟨by omega, by omega, hc⟩
  · intro h
    rcases h with e | ⟨eu, ev, hc⟩
    · subst e
      exact ⟨⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
    · refine ⟨hc, fun w hw => ⟨fun h => ?_, fun h => ?_⟩⟩
      · have := deg_lt_of_mem h
        omega
      · have := deg_lt_of_mem h
        omega

/-- Negative control for reading `≡_*` as identity inside a cut. -/
theorem star_coarser_at_top (j ρ : Nat) :
    ∃ u v, deg u ≤ ρ ∧ deg v ≤ ρ ∧ Star j ρ u v ∧ u ≠ v := by
  have d1 : deg (tower ρ) = ρ := deg_tower ρ
  have d2 : deg (D.join (tower ρ) (tower ρ)) = ρ := by
    show max (deg (tower ρ)) (deg (tower ρ)) = ρ
    rw [d1]; exact Nat.max_self ρ
  refine ⟨tower ρ, .join (tower ρ) (tower ρ), Nat.le_of_eq d1, Nat.le_of_eq d2, ?_, ?_⟩
  · refine (star_cut_iff (Nat.le_of_eq d1) (Nat.le_of_eq d2)).2 (Or.inr ⟨d1, d2, ?_, ?_⟩)
    · exact fun a => ⟨Or.inl, fun h => h.elim id id⟩
    · exact fun n => ⟨Or.inl, fun h => h.elim id id⟩
  · cases ρ with
    | zero => intro h; cases h
    | succ n => intro h; cases h

/-! ## Why the symbol `q` of 1970 and 1981 is needed

`U` is any structure with one binary relation. The hypotheses name the single instances of
Replacement and Separation that the argument consumes. -/

section Scott
variable {U : Type} (mem : U → U → Prop)

abbrev Sub (x y : U) : Prop := ∀ w, mem w x → mem w y
abbrev CoextA (x y : U) : Prop := ∀ w, mem w x ↔ mem w y

/-- With exact singletons, equal incoming membership is identity. -/
theorem incoming_identity (sing : U → U) (hs : ∀ x w, mem w (sing x) ↔ w = x)
    {u v : U} (h : ∀ z, mem u z ↔ mem v z) : u = v :=
  ((hs u v).1 ((h (sing u)).1 ((hs u u).2 rfl))).symm

theorem q_gives_coext_replacement
    (q : U → U) (hq1 : ∀ x, Sub mem x (q x)) (hq2 : ∀ x y, CoextA mem x y → q x = q y)
    (union : ∀ a, ∃ b, ∀ w t, mem w a → mem t w → mem t b)
    (power : ∀ a, ∃ p, ∀ u, Sub mem u a → mem u p)
    (φ : U → U → Prop) (x : U)
    (func : ∀ t, mem t x → ∀ u v, φ t u → φ t v → CoextA mem u v)
    (replEq :
      (∀ t, mem t x → ∀ w w', (∃ u, φ t u ∧ w = q u) → (∃ u, φ t u ∧ w' = q u) → w = w') →
      ∃ c, ∀ t, mem t x → ∀ w, (∃ u, φ t u ∧ w = q u) → mem w c)
    (sep : ∀ p, ∃ y, ∀ u, mem u y ↔ (mem u p ∧ ∃ t, mem t x ∧ φ t u)) :
    ∃ y, ∀ u, mem u y ↔ ∃ t, mem t x ∧ φ t u := by
  obtain ⟨c, hc⟩ := replEq (by
    intro t ht w w' ⟨u, hu, hw⟩ ⟨u', hu', hw'⟩
    rw [hw, hw']
    exact hq2 u u' (func t ht u u' hu hu'))
  obtain ⟨b, hb⟩ := union c
  obtain ⟨p, hp⟩ := power b
  obtain ⟨y, hy⟩ := sep p
  refine ⟨y, fun u => ⟨fun h => ((hy u).1 h).2, ?_⟩⟩
  intro ⟨t, ht, hφ⟩
  refine (hy u).2 ⟨hp u ?_, t, ht, hφ⟩
  intro w hw
  exact hb (q u) w (hc t ht (q u) ⟨u, hφ, rfl⟩) (hq1 u w hw)

end Scott

/-- The hypotheses of `q_gives_coext_replacement` are jointly satisfiable. -/
example : ∃ _ : Unit, ∀ _ : Unit, True ↔ ∃ _ : Unit, True ∧ True :=
  q_gives_coext_replacement (U := Unit) (fun _ _ => True) id (fun _ _ h => h) (fun _ _ _ => rfl)
    (fun _ => ⟨(), fun _ _ _ _ => trivial⟩) (fun _ => ⟨(), fun _ _ => trivial⟩)
    (fun _ _ => True) () (fun _ _ _ _ _ _ _ => Iff.rfl)
    (fun _ => ⟨(), fun _ _ _ _ => trivial⟩)
    (fun _ => ⟨(), fun _ => ⟨fun _ => ⟨trivial, (), trivial, trivial⟩, fun _ => trivial⟩⟩)

/-! ## The extensional quotient costs no grade -/

def simN (j : Nat) : Nat → D → D → Prop
  | 0, _, _ => True
  | n+1, x, y =>
      (∀ k, memK j k x ↔ memK j k y) ∧
      (∀ a, memD a x → ∃ b, memD b y ∧ simN j n a b) ∧
      (∀ b, memD b y → ∃ a, memD a x ∧ simN j n a b)

theorem simN_succ {j n : Nat} {x y : D} : simN j (n+1) x y ↔
    ((∀ k, memK j k x ↔ memK j k y) ∧
      (∀ a, memD a x → ∃ b, memD b y ∧ simN j n a b) ∧
      (∀ b, memD b y → ∃ a, memD a x ∧ simN j n a b)) := Iff.rfl

theorem simN_down {j n : Nat} : ∀ {x y : D}, simN j (n+1) x y → simN j n x y := by
  induction n with
  | zero => intro _ _ _; exact True.intro
  | succ n ih =>
    intro x y h
    obtain ⟨hk, hf, hb⟩ := simN_succ.1 h
    refine simN_succ.2 ⟨hk, fun a ha => ?_, fun b hb' => ?_⟩
    · obtain ⟨b, hb', hs⟩ := hf a ha
      exact ⟨b, hb', ih hs⟩
    · obtain ⟨a, ha, hs⟩ := hb b hb'
      exact ⟨a, ha, ih hs⟩

theorem simN_up {j n : Nat} : ∀ {x y : D}, deg x < n → simN j n x y → simN j (n+1) x y := by
  induction n with
  | zero => intro x y h; omega
  | succ n ih =>
    intro x y hx h
    obtain ⟨hk, hf, hb⟩ := simN_succ.1 h
    refine simN_succ.2 ⟨hk, fun a ha => ?_, fun b hb' => ?_⟩
    · obtain ⟨b, hb', hs⟩ := hf a ha
      have := deg_lt_of_mem ha
      exact ⟨b, hb', ih (by omega) hs⟩
    · obtain ⟨a, ha, hs⟩ := hb b hb'
      have := deg_lt_of_mem ha
      exact ⟨a, ha, ih (by omega) hs⟩

theorem simN_le_down {j m n : Nat} {x y : D} (h : m ≤ n) : simN j n x y → simN j m x y := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hs => ih (simN_down hs)

theorem simN_le_up {j m n : Nat} {x y : D} (hx : deg x < m) (h : m ≤ n) :
    simN j m x y → simN j n x y := by
  induction h with
  | refl => exact id
  | step hk ih => exact fun hs => simN_up (Nat.lt_of_lt_of_le hx hk) (ih hs)

/-- Bisimilarity: equal after identifying coextensive objects hereditarily. -/
def Sim (j : Nat) (x y : D) : Prop := simN j (deg x + 1) x y

theorem sim_iff {j : Nat} {x y : D} : Sim j x y ↔
    ((∀ k, memK j k x ↔ memK j k y) ∧
      (∀ a, memD a x → ∃ b, memD b y ∧ Sim j a b) ∧
      (∀ b, memD b y → ∃ a, memD a x ∧ Sim j a b)) := by
  constructor
  · intro h
    obtain ⟨hk, hf, hb⟩ := simN_succ.1 h
    refine ⟨hk, fun a ha => ?_, fun b hb' => ?_⟩
    · obtain ⟨b, hb', hs⟩ := hf a ha
      have := deg_lt_of_mem ha
      exact ⟨b, hb', simN_le_down (by omega) hs⟩
    · obtain ⟨a, ha, hs⟩ := hb b hb'
      have := deg_lt_of_mem ha
      exact ⟨a, ha, simN_le_down (by omega) hs⟩
  · intro ⟨hk, hf, hb⟩
    refine simN_succ.2 ⟨hk, fun a ha => ?_, fun b hb' => ?_⟩
    · obtain ⟨b, hb', hs⟩ := hf a ha
      have := deg_lt_of_mem ha
      exact ⟨b, hb', simN_le_up (Nat.lt_succ_self _) (by omega) hs⟩
    · obtain ⟨a, ha, hs⟩ := hb b hb'
      have := deg_lt_of_mem ha
      exact ⟨a, ha, simN_le_up (Nat.lt_succ_self _) (by omega) hs⟩

theorem sim_deg_le {j : Nat} (n : Nat) : ∀ {x y : D}, deg x ≤ n → Sim j x y → deg x ≤ deg y := by
  induction n with
  | zero => intro x y hx _; omega
  | succ n ih =>
    intro x y hx h
    by_cases h0 : deg x = 0
    · omega
    · obtain ⟨a, ha, hd⟩ := deg_pos_mem (Nat.pos_of_ne_zero h0)
      obtain ⟨b, hb, hs⟩ := (sim_iff.1 h).2.1 a ha
      have h1 := ih (by omega) hs
      have h2 := deg_lt_of_mem hb
      omega

theorem sim_deg_ge {j : Nat} (n : Nat) : ∀ {x y : D}, deg y ≤ n → Sim j x y → deg y ≤ deg x := by
  induction n with
  | zero => intro x y hy _; omega
  | succ n ih =>
    intro x y hy h
    by_cases h0 : deg y = 0
    · omega
    · obtain ⟨b, hb, hd⟩ := deg_pos_mem (Nat.pos_of_ne_zero h0)
      obtain ⟨a, ha, hs⟩ := (sim_iff.1 h).2.2 b hb
      have h1 := ih (by omega) hs
      have h2 := deg_lt_of_mem ha
      omega

/-- Every graded range `{d | deg d ≤ g}` is a union of bisimilarity classes. -/
theorem sim_deg {j : Nat} {x y : D} (h : Sim j x y) : deg x = deg y :=
  Nat.le_antisymm (sim_deg_le _ (Nat.le_refl _) h) (sim_deg_ge _ (Nat.le_refl _) h)

theorem simN_refl {j : Nat} (n : Nat) : ∀ x : D, simN j n x x := by
  induction n with
  | zero => intro _; exact True.intro
  | succ n ih =>
    intro x
    exact simN_succ.2 ⟨fun _ => Iff.rfl, fun a ha => ⟨a, ha, ih a⟩, fun a ha => ⟨a, ha, ih a⟩⟩

theorem sim_refl {j : Nat} (x : D) : Sim j x x := simN_refl _ x

theorem simN_symm {j n : Nat} : ∀ {x y : D}, simN j n x y → simN j n y x := by
  induction n with
  | zero => intro _ _ _; exact True.intro
  | succ n ih =>
    intro x y h
    obtain ⟨hk, hf, hb⟩ := simN_succ.1 h
    refine simN_succ.2 ⟨fun k => (hk k).symm, fun b hb' => ?_, fun a ha => ?_⟩
    · obtain ⟨a, ha, hs⟩ := hb b hb'
      exact ⟨a, ha, ih hs⟩
    · obtain ⟨b, hb', hs⟩ := hf a ha
      exact ⟨b, hb', ih hs⟩

theorem sim_symm {j : Nat} {x y : D} (h : Sim j x y) : Sim j y x := by
  have e := sim_deg h
  have h' : simN j (deg x + 1) y x := simN_symm h
  rw [e] at h'
  exact h'

theorem simN_trans {j n : Nat} :
    ∀ {x y z : D}, simN j n x y → simN j n y z → simN j n x z := by
  induction n with
  | zero => intro _ _ _ _ _; exact True.intro
  | succ n ih =>
    intro x y z h1 h2
    obtain ⟨k1, f1, b1⟩ := simN_succ.1 h1
    obtain ⟨k2, f2, b2⟩ := simN_succ.1 h2
    refine simN_succ.2 ⟨fun k => (k1 k).trans (k2 k), fun a ha => ?_, fun c hc => ?_⟩
    · obtain ⟨b, hb, s1⟩ := f1 a ha
      obtain ⟨c, hc, s2⟩ := f2 b hb
      exact ⟨c, hc, ih s1 s2⟩
    · obtain ⟨b, hb, s2⟩ := b2 c hc
      obtain ⟨a, ha, s1⟩ := b1 b hb
      exact ⟨a, ha, ih s1 s2⟩

theorem sim_trans {j : Nat} {x y z : D} (h1 : Sim j x y) (h2 : Sim j y z) : Sim j x z := by
  have e := sim_deg h1
  have h2' : simN j (deg x + 1) y z := by rw [e]; exact h2
  exact simN_trans h1 h2'

/-- Membership of the quotient: `a` is bisimilar to a member of `x`. -/
abbrev memS (j : Nat) (a x : D) : Prop := ∃ a', memD a' x ∧ Sim j a a'

theorem memS_congr {j : Nat} {a b x y : D} (hab : Sim j a b) (hxy : Sim j x y)
    (h : memS j a x) : memS j b y := by
  obtain ⟨a', ha', hs⟩ := h
  obtain ⟨b', hb', hs'⟩ := (sim_iff.1 hxy).2.1 a' ha'
  exact ⟨b', hb', sim_trans (sim_trans (sim_symm hab) hs) hs'⟩

/-- Extensionality of `(memK, memS)` with `Sim` as equality, in both directions. -/
theorem sim_iff_ext {j : Nat} {x y : D} :
    Sim j x y ↔ ((∀ k, memK j k x ↔ memK j k y) ∧ ∀ a, memS j a x ↔ memS j a y) := by
  constructor
  · intro h
    exact ⟨(sim_iff.1 h).1, fun a =>
      ⟨memS_congr (sim_refl a) h, memS_congr (sim_refl a) (sim_symm h)⟩⟩
  · intro ⟨hk, h⟩
    refine sim_iff.2 ⟨hk, fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨b, hb, hs⟩ := (h a).1 ⟨a, ha, sim_refl a⟩
      exact ⟨b, hb, hs⟩
    · obtain ⟨a, ha, hs⟩ := (h b).2 ⟨b, hb, sim_refl b⟩
      exact ⟨a, ha, sim_symm hs⟩

/-- The quotient is proper: the empty seed `a_0` and an unarrived seed are identified. -/
theorem empty_seeds_identified (j : Nat) :
    Sim j (.seed 0) (.seed (j+1)) ∧ D.seed 0 ≠ D.seed (j+1) := by
  refine ⟨sim_iff.2 ⟨fun k => ⟨fun h => ?_, fun h => ?_⟩,
    fun _ h => False.elim h, fun _ h => False.elim h⟩, fun h => by cases h⟩
  · have h' : k = 0 ∧ 1 ≤ 0 ∧ 0 ≤ j := h
    omega
  · have h' : k = j + 1 ∧ 1 ≤ j + 1 ∧ j + 1 ≤ j := h
    omega

/-! ## Replacement: which images have a collector -/

inductive Obj where
  | num : Nat → Obj
  | set : D → Obj

def memO (j : Nat) : Obj → D → Prop
  | .num n, x => memK j n x
  | .set a, x => memD a x

theorem memO_join {j : Nat} {t : Obj} {p q : D} :
    memO j t (.join p q) ↔ memO j t p ∨ memO j t q := by
  cases t <;> exact Iff.rfl

/-- The 1981 overset form (p. 288): some `y` of degree at most `gy` contains every output. -/
abbrev Collects (j gy : Nat) (R : Obj → D → Prop) (x : D) : Prop :=
  ∃ y, deg y ≤ gy ∧ ∀ t z, memO j t x → R t z → memD z y

theorem collect (j g : Nat) (R : Obj → D → Prop) (x : D)
    (func : ∀ t, memO j t x → ∀ u v, R t u → R t v → u = v)
    (bound : ∀ t z, memO j t x → R t z → deg z ≤ g) :
    ∃ y, deg y ≤ g + 1 ∧ ∀ t z, memO j t x → R t z → memD z y := by
  induction x with
  | seed i =>
    by_cases h : ∃ z, memO j (.num i) (.seed i) ∧ R (.num i) z
    · obtain ⟨z, hm, hr⟩ := h
      refine ⟨.br z, ?_, ?_⟩
      · have := bound _ _ hm hr
        show deg z + 1 ≤ g + 1
        omega
      · intro t z' ht hr'
        cases t with
        | set a => exact False.elim ht
        | num n =>
          have hn : n = i ∧ 1 ≤ i ∧ i ≤ j := ht
          have e : n = i := hn.1
          subst e
          exact func _ hm _ _ hr' hr
    · refine ⟨.seed 0, Nat.zero_le _, ?_⟩
      intro t z' ht hr'
      cases t with
      | set a => exact False.elim ht
      | num n =>
        have hn : n = i ∧ 1 ≤ i ∧ i ≤ j := ht
        have e : n = i := hn.1
        subst e
        exact False.elim (h ⟨z', ht, hr'⟩)
  | br a _ =>
    have hm : memO j (.set a) (.br a) := rfl
    by_cases h : ∃ z, R (.set a) z
    · obtain ⟨z, hr⟩ := h
      refine ⟨.br z, ?_, ?_⟩
      · have := bound _ _ hm hr
        show deg z + 1 ≤ g + 1
        omega
      · intro t z' ht hr'
        cases t with
        | num n => exact False.elim ht
        | set b =>
          have e : b = a := ht
          subst e
          exact func _ hm _ _ hr' hr
    · refine ⟨.seed 0, Nat.zero_le _, ?_⟩
      intro t z' ht hr'
      cases t with
      | num n => exact False.elim ht
      | set b =>
        have e : b = a := ht
        subst e
        exact False.elim (h ⟨z', hr'⟩)
  | join p q ihp ihq =>
    obtain ⟨y1, d1, c1⟩ := ihp (fun t ht => func t (memO_join.2 (Or.inl ht)))
      (fun t z ht => bound t z (memO_join.2 (Or.inl ht)))
    obtain ⟨y2, d2, c2⟩ := ihq (fun t ht => func t (memO_join.2 (Or.inr ht)))
      (fun t z ht => bound t z (memO_join.2 (Or.inr ht)))
    refine ⟨.join y1 y2, Nat.max_le.2 ⟨d1, d2⟩, ?_⟩
    intro t z ht hr
    rcases memO_join.1 ht with h | h
    · exact Or.inl (c1 t z h hr)
    · exact Or.inr (c2 t z h hr)

/-- A relation that is single-valued on the members of `x` has a collector of degree `≤ gy`
exactly when every output has degree `< gy`. No condition on the matrix of `R` enters. -/
theorem replacement_iff (j gy : Nat) (R : Obj → D → Prop) (x : D)
    (func : ∀ t, memO j t x → ∀ u v, R t u → R t v → u = v) :
    Collects j gy R x ↔ ∀ t z, memO j t x → R t z → deg z < gy := by
  constructor
  · intro ⟨y, hy, hc⟩ t z ht hr
    have := deg_lt_of_mem (hc t z ht hr)
    omega
  · intro h
    cases gy with
    | zero =>
      exact ⟨.seed 0, Nat.le_refl _, fun t z ht hr => absurd (h t z ht hr) (Nat.not_lt_zero _)⟩
    | succ g =>
      exact collect j g R x func (fun t z ht hr => Nat.le_of_lt_succ (h t z ht hr))

/-- The graph of a function on the set sort, as a Replacement matrix. -/
abbrev graphOf (F : D → D) : Obj → D → Prop := fun t z => ∃ a, t = .set a ∧ z = F a

theorem graph_func (F : D → D) (j : Nat) (x : D) :
    ∀ t, memO j t x → ∀ u v, graphOf F t u → graphOf F t v → u = v := by
  intro t _ u v ⟨a, ha, hu⟩ ⟨b, hb, hv⟩
  rw [ha] at hb
  cases hb
  rw [hu, hv]

/-- A function admits a Replacement collector `c` grades above every input set exactly when it
raises degree by at most `c`. This is the 1981 restriction `f(φ(u)) ≤ f(u) + 1` (p. 290) with
`c` in place of `1`, shown necessary as well as sufficient. -/
theorem fixed_cost_iff (j : Nat) (F : D → D) (c : Nat) :
    (∀ x, Collects j (deg x + c) (graphOf F) x) ↔ ∀ a, deg (F a) ≤ deg a + c := by
  constructor
  · intro h a
    have h1 := (replacement_iff j _ _ _ (graph_func F j _)).1 (h (.br a))
      (.set a) (F a) rfl ⟨a, rfl, rfl⟩
    have e : deg (D.br a) = deg a + 1 := rfl
    omega
  · intro h x
    refine (replacement_iff j _ _ _ (graph_func F j _)).2 ?_
    intro t z ht ⟨a, ha, hz⟩
    subst ha
    subst hz
    have h1 := deg_lt_of_mem (show memD a x from ht)
    have h2 := h a
    omega

/-- Terms of the set sort in one variable. -/
inductive Tm where
  | var : Tm
  | seed : Nat → Tm
  | br : Tm → Tm
  | join : Tm → Tm → Tm

def Tm.eval (a : D) : Tm → D
  | .var => a
  | .seed i => .seed i
  | .br t => .br (t.eval a)
  | .join s t => .join (s.eval a) (t.eval a)

def Tm.cost : Tm → Nat
  | .var => 0
  | .seed _ => 0
  | .br t => t.cost + 1
  | .join s t => max s.cost t.cost

theorem Tm.deg_eval (τ : Tm) (a : D) : deg (τ.eval a) ≤ deg a + τ.cost := by
  induction τ with
  | var => exact Nat.le_add_right _ _
  | seed i => exact Nat.zero_le _
  | br t ih =>
    show deg (t.eval a) + 1 ≤ deg a + (t.cost + 1)
    omega
  | join s t ihs iht =>
    have h1 := Nat.le_max_left s.cost t.cost
    have h2 := Nat.le_max_right s.cost t.cost
    refine Nat.max_le.2 ⟨?_, ?_⟩
    · show deg (s.eval a) ≤ deg a + max s.cost t.cost
      omega
    · show deg (t.eval a) ≤ deg a + max s.cost t.cost
      omega

/-- Term-witnessed Replacement costs the bracket depth of the term, for every input. -/
theorem term_fixed_cost (j : Nat) (τ : Tm) (x : D) :
    Collects j (deg x + τ.cost) (graphOf (fun a => τ.eval a)) x :=
  (fixed_cost_iff j (fun a => τ.eval a) τ.cost).2 (fun a => τ.deg_eval a) x

/-- A function defined by recursion on the process, as the stock `s` of 1961 p. 207 allows.
It doubles the bracket depth. -/
def T : D → D
  | .seed i => .seed i
  | .br x => .br (.br (T x))
  | .join x y => .join (T x) (T y)

theorem deg_T (x : D) : deg (T x) = 2 * deg x := by
  induction x with
  | seed i => rfl
  | br x ih =>
    show deg (T x) + 1 + 1 = 2 * (deg x + 1)
    omega
  | join x y ihx ihy =>
    show max (deg (T x)) (deg (T y)) = 2 * max (deg x) (deg y)
    rw [ihx, ihy]
    by_cases h : deg x ≤ deg y
    · rw [Nat.max_eq_right h, Nat.max_eq_right (show 2 * deg x ≤ 2 * deg y by omega)]
    · rw [Nat.max_eq_left (show deg y ≤ deg x by omega),
        Nat.max_eq_left (show 2 * deg y ≤ 2 * deg x by omega)]

/-- With every input set of degree at most `g` and the collector `c` grades higher, the
Replacement instance for `T` holds exactly when `g < c + 2`. The required slack grows with
the range itself, so no constraint of the form `w_y ≥ w_x + c` expresses it. -/
theorem T_graded_iff (j g c : Nat) :
    (∀ x, deg x ≤ g → Collects j (g + c) (graphOf T) x) ↔ g < c + 2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hg
    have e : deg (D.br (tower (g - 1))) = g := by
      show deg (tower (g - 1)) + 1 = g
      rw [deg_tower]
      omega
    have h1 := (replacement_iff j _ _ _ (graph_func T j _)).1
      (h (.br (tower (g - 1))) (Nat.le_of_eq e)) (.set (tower (g - 1))) (T (tower (g - 1)))
      rfl ⟨_, rfl, rfl⟩
    rw [deg_T, deg_tower] at h1
    omega
  · intro hg x hx
    refine (replacement_iff j _ _ _ (graph_func T j _)).2 ?_
    intro t z ht ⟨a, ha, hz⟩
    subst ha
    subst hz
    have h1 := deg_lt_of_mem (show memD a x from ht)
    rw [deg_T]
    omega

theorem T_no_fixed_cost (j c : Nat) : ¬ ∀ x, Collects j (deg x + c) (graphOf T) x := by
  intro h
  have h1 := (fixed_cost_iff j T c).1 h (tower (c + 1))
  rw [deg_T, deg_tower] at h1
  omega

/-- The singleton map `t ↦ [t]` on a set whose member has degree `ρ`: every output lies in
the cut of degree `ρ + 1`, no object of that cut collects them, and degree `ρ + 2` does. -/
theorem singleton_image_escapes (j ρ : Nat) :
    ∃ x, deg x = ρ + 1 ∧
      (∀ t z, memO j t x → graphOf D.br t z → deg z = ρ + 1) ∧
      ¬ Collects j (ρ + 1) (graphOf D.br) x ∧ Collects j (ρ + 2) (graphOf D.br) x := by
  have e : deg (D.br (tower ρ)) = ρ + 1 := by
    show deg (tower ρ) + 1 = ρ + 1
    rw [deg_tower]
  refine ⟨.br (tower ρ), e, ?_, ?_, ?_⟩
  · intro t z ht ⟨a, ha, hz⟩
    subst ha
    subst hz
    have e' : a = tower ρ := ht
    subst e'
    exact e
  · intro h
    have h1 := (replacement_iff j _ _ _ (graph_func D.br j _)).1 h
      (.set (tower ρ)) (.br (tower ρ)) rfl ⟨_, rfl, rfl⟩
    omega
  · refine (replacement_iff j _ _ _ (graph_func D.br j _)).2 ?_
    intro t z ht ⟨a, ha, hz⟩
    subst ha
    subst hz
    have e' : a = tower ρ := ht
    subst e'
    omega

/-! ## The finite cut: normalized words over `a_0..a_m` -/

def seeds : Nat → List D
  | 0 => [.seed 0]
  | m+1 => .seed (m+1) :: seeds m

/-- All sums of nonempty subfamilies of a list of kernels, in list order. -/
def joins : List D → List D
  | [] => []
  | t :: ts => t :: (joins ts ++ (joins ts).map (D.join t))

/-- `layer m r` is `D_r = P⁺(A ⊔ {[d] : d ∈ D_{r-1}})`. -/
def layer (m : Nat) : Nat → List D
  | 0 => joins (seeds m)
  | r+1 => joins (seeds m ++ (layer m r).map D.br)

theorem joins_length (L : List D) : (joins L).length + 1 = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    show ((joins ts ++ (joins ts).map (D.join t)).length + 1) + 1 = 2 ^ (ts.length + 1)
    rw [List.length_append, List.length_map, Nat.pow_succ]
    omega

theorem seeds_length (m : Nat) : (seeds m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => show (seeds m).length + 1 = m + 1 + 1; rw [ih]

/-- The ambient sizes `d_r = 2^(m+1+d_{r-1}) - 1` of the table in `ZF.md`. -/
theorem layer_size_zero (m : Nat) : (layer m 0).length + 1 = 2 ^ (m + 1) := by
  show (joins (seeds m)).length + 1 = 2 ^ (m + 1)
  rw [joins_length, seeds_length]

theorem layer_size_succ (m r : Nat) :
    (layer m (r+1)).length + 1 = 2 ^ (m + 1 + (layer m r).length) := by
  show (joins (seeds m ++ (layer m r).map D.br)).length + 1 = _
  rw [joins_length, List.length_append, List.length_map, seeds_length]

theorem mem_seeds {m : Nat} {t : D} (h : t ∈ seeds m) : ∃ i, t = .seed i := by
  induction m with
  | zero => exact ⟨0, List.mem_singleton.1 h⟩
  | succ m ih =>
    have h' : t ∈ D.seed (m+1) :: seeds m := h
    rcases List.mem_cons.1 h' with h' | h'
    · exact ⟨_, h'⟩
    · exact ih h'

theorem seed0_mem_seeds (m : Nat) : D.seed 0 ∈ seeds m := by
  induction m with
  | zero => exact List.mem_cons_self ..
  | succ m ih => exact List.mem_cons_of_mem _ ih

theorem self_mem_joins {t : D} {L : List D} (h : t ∈ L) : t ∈ joins L := by
  induction L with
  | nil => cases h
  | cons s ss ih =>
    show t ∈ s :: (joins ss ++ (joins ss).map (D.join s))
    rcases List.mem_cons.1 h with h | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih h))

theorem mem_joins_tags {L : List D} :
    ∀ {y a : D}, y ∈ joins L → memD a y → ∃ t, t ∈ L ∧ memD a t := by
  induction L with
  | nil => intro y a hy _; cases hy
  | cons s ss ih =>
    intro y a hy ha
    have hy' : y ∈ s :: (joins ss ++ (joins ss).map (D.join s)) := hy
    rcases List.mem_cons.1 hy' with e | h
    · subst e
      exact ⟨_, List.mem_cons_self .., ha⟩
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨t, ht, hm⟩ := ih h ha
        exact ⟨t, List.mem_cons_of_mem _ ht, hm⟩
      · obtain ⟨y', hj, e⟩ := List.mem_map.1 h
        subst e
        have ha' : memD a s ∨ memD a y' := ha
        rcases ha' with ha' | ha'
        · exact ⟨s, List.mem_cons_self .., ha'⟩
        · obtain ⟨t, ht, hm⟩ := ih hj ha'
          exact ⟨t, List.mem_cons_of_mem _ ht, hm⟩

/-- Representation lemma for kernels: any selection of the listed kernels is either empty or
is the exact kernel family of one listed word. -/
theorem joins_select (P : D → Prop) (L : List D) :
    (∀ t, t ∈ L → ¬ P t) ∨
    ∃ y, y ∈ joins L ∧ ∀ a, memD a y ↔ ∃ t, t ∈ L ∧ P t ∧ memD a t := by
  induction L with
  | nil => exact Or.inl (fun t ht => by cases ht)
  | cons s ss ih =>
    by_cases hp : P s
    · right
      rcases ih with hn | ⟨y, hy, hm⟩
      · refine ⟨s, self_mem_joins (List.mem_cons_self ..), fun a => ⟨fun h =>
          ⟨s, List.mem_cons_self .., hp, h⟩, ?_⟩⟩
        intro ⟨t', ht', hp', h⟩
        rcases List.mem_cons.1 ht' with e | ht'
        · subst e; exact h
        · exact absurd hp' (hn t' ht')
      · refine ⟨.join s y, ?_, fun a => ⟨?_, ?_⟩⟩
        · show D.join s y ∈ s :: (joins ss ++ (joins ss).map (D.join s))
          exact List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_map.2 ⟨y, hy, rfl⟩))
        · intro h
          have h' : memD a s ∨ memD a y := h
          rcases h' with h' | h'
          · exact ⟨s, List.mem_cons_self .., hp, h'⟩
          · obtain ⟨t', ht', hp', h''⟩ := (hm a).1 h'
            exact ⟨t', List.mem_cons_of_mem _ ht', hp', h''⟩
        · intro ⟨t', ht', hp', h⟩
          rcases List.mem_cons.1 ht' with e | ht'
          · subst e; exact Or.inl h
          · exact Or.inr ((hm a).2 ⟨t', ht', hp', h⟩)
    · rcases ih with hn | ⟨y, hy, hm⟩
      · left
        intro t' ht'
        rcases List.mem_cons.1 ht' with e | ht'
        · subst e; exact hp
        · exact hn t' ht'
      · right
        refine ⟨y, ?_, fun a => ⟨?_, ?_⟩⟩
        · show y ∈ s :: (joins ss ++ (joins ss).map (D.join s))
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hy)
        · intro h
          obtain ⟨t', ht', hp', h'⟩ := (hm a).1 h
          exact ⟨t', List.mem_cons_of_mem _ ht', hp', h'⟩
        · intro ⟨t', ht', hp', h⟩
          rcases List.mem_cons.1 ht' with e | ht'
          · subst e; exact absurd hp' hp
          · exact (hm a).2 ⟨t', ht', hp', h⟩

theorem mem_layer_succ {m r : Nat} {y z : D} (hy : y ∈ layer m (r+1)) (hz : memD z y) :
    z ∈ layer m r := by
  have hy' : y ∈ joins (seeds m ++ (layer m r).map D.br) := hy
  obtain ⟨t, ht, hm⟩ := mem_joins_tags hy' hz
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨i, e⟩ := mem_seeds ht
    subst e
    exact False.elim hm
  · obtain ⟨d, hd, e⟩ := List.mem_map.1 ht
    subst e
    have e' : z = d := hm
    subst e'
    exact hd

/-- Unrelativised Replacement in the single finite universe `K_j ⊔ layer m (r+1)`: an instance
has a collector in the universe exactly when every output that lies in the universe already
lies one layer down. The uniqueness proviso plays no part, in either form. -/
theorem cut_replacement_iff (m j r : Nat) (R : Obj → D → Prop) (x : D) :
    (∃ y, y ∈ layer m (r+1) ∧
        ∀ t z, memO j t x → R t z → z ∈ layer m (r+1) → memD z y) ↔
    (∀ t z, memO j t x → R t z → z ∈ layer m (r+1) → z ∈ layer m r) := by
  constructor
  · intro ⟨y, hy, hc⟩ t z ht hr hz
    exact mem_layer_succ hy (hc t z ht hr hz)
  · intro h
    rcases joins_select (fun tag => ∃ d, tag = D.br d ∧ ∃ t, memO j t x ∧ R t d)
        (seeds m ++ (layer m r).map D.br) with hn | ⟨y, hy, hm⟩
    · refine ⟨.seed 0, self_mem_joins (List.mem_append_left _ (seed0_mem_seeds m)), ?_⟩
      intro t z ht hr hz
      exact False.elim (hn (.br z)
        (List.mem_append_right _ (List.mem_map.2 ⟨z, h t z ht hr hz, rfl⟩))
        ⟨z, rfl, t, ht, hr⟩)
    · refine ⟨y, hy, ?_⟩
      intro t z ht hr hz
      exact (hm z).2 ⟨.br z,
        List.mem_append_right _ (List.mem_map.2 ⟨z, h t z ht hr hz, rfl⟩),
        ⟨z, rfl, t, ht, hr⟩, rfl⟩

/-! ## Range extension and uniform shift on the numeral sort

A variable of weight `w` ranges over `{0, .., m + w}` (1981 p. 288 with `m = m_{-1}`). -/

inductive NTm where
  | var : Nat → NTm
  | zero : NTm
  | succ : NTm → NTm

def NTm.eval (e : Nat → Nat) : NTm → Nat
  | .var i => e i
  | .zero => 0
  | .succ t => t.eval e + 1

inductive Fm where
  | eq : NTm → NTm → Fm
  | neg : Fm → Fm
  | and : Fm → Fm → Fm
  | or : Fm → Fm → Fm
  | all : Nat → Nat → Fm → Fm
  | ex : Nat → Nat → Fm → Fm

def upd (e : Nat → Nat) (v n : Nat) : Nat → Nat := fun i => if i = v then n else e i

/-- `all v w A` binds variable `v` with weight `w`. -/
def Fm.sat (m : Nat) : Fm → (Nat → Nat) → Prop
  | .eq s t, e => s.eval e = t.eval e
  | .neg A, e => ¬ A.sat m e
  | .and A B, e => A.sat m e ∧ B.sat m e
  | .or A B, e => A.sat m e ∨ B.sat m e
  | .all v w A, e => ∀ n, n ≤ m + w → A.sat m (upd e v n)
  | .ex v w A, e => ∃ n, n ≤ m + w ∧ A.sat m (upd e v n)

/-- `F*` of 1981 p. 306: every weight superscript raised by one. -/
def Fm.raise : Fm → Fm
  | .eq s t => .eq s t
  | .neg A => .neg A.raise
  | .and A B => .and A.raise B.raise
  | .or A B => .or A.raise B.raise
  | .all v w A => .all v (w+1) A.raise
  | .ex v w A => .ex v (w+1) A.raise

/-- Raising all weights is the same as raising the bound `m` on constant termoids. -/
theorem raise_sat (A : Fm) : ∀ (m : Nat) (e : Nat → Nat), A.raise.sat m e ↔ A.sat (m+1) e := by
  induction A with
  | eq s t => intro m e; exact Iff.rfl
  | neg A ih => intro m e; exact not_congr (ih m e)
  | and A B iha ihb => intro m e; exact and_congr (iha m e) (ihb m e)
  | or A B iha ihb => intro m e; exact or_congr (iha m e) (ihb m e)
  | all v w A ih =>
    intro m e
    constructor
    · intro h n hn
      exact (ih m _).1 (h n (by omega))
    · intro h n hn
      exact (ih m _).2 (h n (by omega))
  | ex v w A ih =>
    intro m e
    constructor
    · intro ⟨n, hn, h⟩
      exact ⟨n, by omega, (ih m _).1 h⟩
    · intro ⟨n, hn, h⟩
      exact ⟨n, by omega, (ih m _).2 h⟩

def numeral : Nat → NTm
  | 0 => .zero
  | k+1 => .succ (numeral k)

theorem numeral_eval (k : Nat) (e : Nat → Nat) : (numeral k).eval e = k := by
  induction k with
  | zero => rfl
  | succ k ih => show (numeral k).eval e + 1 = k + 1; rw [ih]

/-- "The numeral `p^k(α_1)` is the last event of the range of weight 0":
`∃x⁰ (x = p^k(0) ∧ ∀y⁰ ¬ y = p(x))`. -/
def topIs (k : Nat) : Fm :=
  .ex 0 0 (.and (.eq (.var 0) (numeral k))
    (.all 1 0 (.neg (.eq (.var 1) (.succ (.var 0))))))

theorem topIs_sat (k m : Nat) (e : Nat → Nat) : (topIs k).sat m e ↔ k = m := by
  have u1 : ∀ n, upd e 0 n 0 = n := fun n => rfl
  have u2 : ∀ n y, upd (upd e 0 n) 1 y 1 = y := fun n y => rfl
  have u3 : ∀ n y, upd (upd e 0 n) 1 y 0 = n := fun n y => rfl
  have key : (topIs k).sat m e ↔
      ∃ n, n ≤ m + 0 ∧ (n = k ∧ ∀ y, y ≤ m + 0 → ¬ y = n + 1) := by
    show (∃ n, n ≤ m + 0 ∧ (upd e 0 n 0 = (numeral k).eval (upd e 0 n) ∧
      ∀ y, y ≤ m + 0 → ¬ upd (upd e 0 n) 1 y 1 = upd (upd e 0 n) 1 y 0 + 1)) ↔ _
    simp only [numeral_eval, u1, u2, u3]
  rw [key]
  constructor
  · intro ⟨n, hn, hk, h⟩
    subst hk
    apply Classical.byContradiction
    intro hne
    exact h (n + 1) (by omega) rfl
  · intro hk
    subst hk
    exact ⟨k, by omega, rfl, fun y hy h => by omega⟩

/-- `SP1` (`F ⊃ F*`) is false in the range model with bound `m`, for every `m`, at a closed
formula whose only constant termoid `p^m(α_1)` is within that bound. -/
theorem sp1_fails (m : Nat) (e : Nat → Nat) :
    (topIs m).sat m e ∧ ¬ (topIs m).raise.sat m e := by
  refine ⟨(topIs_sat m m e).2 rfl, fun h => ?_⟩
  have := (topIs_sat m (m+1) e).1 ((raise_sat _ m e).1 h)
  omega

/-- `SP2` (`F* ⊃ F`) fails at the negation of the same formula. -/
theorem sp2_fails (m : Nat) (e : Nat → Nat) :
    (Fm.neg (topIs m)).raise.sat m e ∧ ¬ (Fm.neg (topIs m)).sat m e := by
  refine ⟨fun h => ?_, fun h => h ((topIs_sat m m e).2 rfl)⟩
  have := (topIs_sat m (m+1) e).1 ((raise_sat _ m e).1 h)
  omega

/-- Existential formulas: quantifier-free literals under `∧`, `∨`, `∃`. -/
inductive Exi : Fm → Prop where
  | eq (s t : NTm) : Exi (.eq s t)
  | neq (s t : NTm) : Exi (.neg (.eq s t))
  | and {A B : Fm} : Exi A → Exi B → Exi (.and A B)
  | or {A B : Fm} : Exi A → Exi B → Exi (.or A B)
  | ex (v w : Nat) {A : Fm} : Exi A → Exi (.ex v w A)

/-- Universal formulas: quantifier-free literals under `∧`, `∨`, `∀`. -/
inductive Uni : Fm → Prop where
  | eq (s t : NTm) : Uni (.eq s t)
  | neq (s t : NTm) : Uni (.neg (.eq s t))
  | and {A B : Fm} : Uni A → Uni B → Uni (.and A B)
  | or {A B : Fm} : Uni A → Uni B → Uni (.or A B)
  | all (v w : Nat) {A : Fm} : Uni A → Uni (.all v w A)

theorem exi_mono {A : Fm} (h : Exi A) :
    ∀ (m : Nat) (e : Nat → Nat), A.sat m e → A.sat (m+1) e := by
  induction h with
  | eq s t => intro m e h; exact h
  | neq s t => intro m e h; exact h
  | and _ _ iha ihb => intro m e h; exact ⟨iha m e h.1, ihb m e h.2⟩
  | or _ _ iha ihb => intro m e h; exact h.elim (fun h => Or.inl (iha m e h)) (fun h => Or.inr (ihb m e h))
  | ex v w _ ih =>
    intro m e ⟨n, hn, h⟩
    exact ⟨n, by omega, ih m _ h⟩

theorem uni_anti {A : Fm} (h : Uni A) :
    ∀ (m : Nat) (e : Nat → Nat), A.sat (m+1) e → A.sat m e := by
  induction h with
  | eq s t => intro m e h; exact h
  | neq s t => intro m e h; exact h
  | and _ _ iha ihb => intro m e h; exact ⟨iha m e h.1, ihb m e h.2⟩
  | or _ _ iha ihb => intro m e h; exact h.elim (fun h => Or.inl (iha m e h)) (fun h => Or.inr (ihb m e h))
  | all v w _ ih =>
    intro m e h n hn
    exact ih m _ (h n (by omega))

/-- `SP1` holds for existential formulas and `SP2` for universal ones. `sp1_fails` is a
formula `∃∀`, so the first class cannot be widened by one quantifier alternation. -/
theorem sp1_exi {A : Fm} (h : Exi A) (m : Nat) (e : Nat → Nat) :
    A.sat m e → A.raise.sat m e := fun hs => (raise_sat A m e).2 (exi_mono h m e hs)

theorem sp2_uni {A : Fm} (h : Uni A) (m : Nat) (e : Nat → Nat) :
    A.raise.sat m e → A.sat m e := fun hs => uni_anti h m e ((raise_sat A m e).1 hs)

section Ext
variable {U : Type} (gr : U → Nat)

abbrev AllG (g : Nat) (P : U → Prop) : Prop := ∀ u, gr u ≤ g → P u

/-- `(Ext)` for `B(x) := C ∨ ∃y^b (y = x)` is equivalent to: `C` holds, or the range did not
grow. So deciding which `B` admit `(Ext)` decides the truth of every closed `C`. -/
theorem ext_reduction (b c : Nat) (C : Prop) :
    (AllG gr b (fun x => C ∨ ∃ y, gr y ≤ b ∧ y = x) →
      AllG gr c (fun x => C ∨ ∃ y, gr y ≤ b ∧ y = x)) ↔
    (C ∨ ∀ u, gr u ≤ c → gr u ≤ b) := by
  constructor
  · intro h
    have hc := h (fun x hx => Or.inr ⟨x, hx, rfl⟩)
    by_cases hC : C
    · exact Or.inl hC
    · right
      intro u hu
      rcases hc u hu with h' | ⟨y, hy, e⟩
      · exact absurd h' hC
      · subst e; exact hy
  · intro h _ x hx
    rcases h with hC | hr
    · exact Or.inl hC
    · exact Or.inr ⟨x, hr x hx, rfl⟩

/-- The schema `(Ext)` for all `B` holds only when the two ranges coincide. -/
theorem ext_schema_collapse (b c : Nat) :
    (∀ P : U → Prop, AllG gr b P → AllG gr c P) ↔ ∀ u, gr u ≤ c → gr u ≤ b :=
  ⟨fun h => h (fun u => gr u ≤ b) (fun _ hu => hu), fun h _ hP u hu => hP u (h u hu)⟩

end Ext

/-- A finite Carnap presentation of `∀x^w B` in the numeral range model with bound `m`. -/
abbrev Ca (m w : Nat) (B : Nat → Prop) : Prop := ∀ n, n ≤ m + w → B n

/-- Clause A of 1961, `∃β (β = p^k(α))`, with the witness at weight `g`. -/
abbrev SuccEx (m g k : Nat) (n : Nat) : Prop := ∃ y, y ≤ m + g ∧ y = n + k

theorem ca_succ_iff (m w g k : Nat) : Ca m w (SuccEx m g k) ↔ w + k ≤ g := by
  constructor
  · intro h
    obtain ⟨y, hy, e⟩ := h (m + w) (Nat.le_refl _)
    omega
  · intro h n hn
    exact ⟨n + k, by omega, rfl⟩

/-- The ext-property of 1981 p. 304 for this presentation: it extends from `b` to `c` with the
witness weight kept exactly when the presentation was vacuous (`g < b + k`) or the witness
already had the slack (`c + k ≤ g`). Arithmetic; it restates `RangeAudit.iterIff`. -/
theorem ca_ext_iff (m b c g k : Nat) :
    (Ca m b (SuccEx m g k) → Ca m c (SuccEx m g k)) ↔ (g < b + k ∨ c + k ≤ g) := by
  rw [ca_succ_iff, ca_succ_iff]
  omega

/-- The least normal weight `g = b + k` admits no extension, while the uniformly shifted
presentation holds. -/
theorem ca_least_weight (m b c k : Nat) (h : b < c) :
    Ca m b (SuccEx m (b + k) k) ∧ ¬ Ca m c (SuccEx m (b + k) k) ∧ Ca m c (SuccEx m (c + k) k) := by
  rw [ca_succ_iff, ca_succ_iff, ca_succ_iff]
  omega

end Feasnum.ZfTransfer
