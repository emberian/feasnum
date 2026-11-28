import Init

namespace Feasnum.RangeAudit

-- Prefix indices are inclusive maxima. Arithmetic is metatheoretic here.
def All (cap : Nat) (p : Nat → Prop) := ∀ n, n ≤ cap → p n
def Denotes (horizon t : Nat) := t ≤ horizon

theorem instantiate {cap t : Nat} {p : Nat → Prop}
    (h : All cap p) (inRange : t ≤ cap) : p t := h t inRange

theorem restrict {b c : Nat} (hbc : b ≤ c) {p : Nat → Prop}
    (h : All c p) : All b p := fun n hn => h n (Nat.le_trans hn hbc)

-- t = successor of zero. It denotes and has no free slots.
theorem groundEscape :
    All 0 (fun n => n = 0) ∧ Denotes 1 1 ∧ (1 : Nat) ≠ 0 := by
  exact ⟨fun n h => by omega, Nat.le_refl 1, by decide⟩

theorem rangeExtensionFails (b c : Nat) (h : b < c) :
    ∃ p : Nat → Prop, All b p ∧ ¬ All c p := by
  refine ⟨fun n => n ≤ b, fun _ hn => hn, ?_⟩
  intro hc
  have bad := hc c (Nat.le_refl c)
  omega

-- The witness-grade requirement is exact, including the endpoint.
def Iter (b c k : Nat) := All b (fun n => ∃ y, y ≤ c ∧ y = n + k)

theorem iterIff (b c k : Nat) : Iter b c k ↔ b + k ≤ c := by
  constructor
  · intro alln
    obtain ⟨_, hy, rfl⟩ := alln b (Nat.le_refl b)
    exact hy
  · intro h n hn
    exact ⟨n + k, by omega, rfl⟩

-- Moving just the input binder of an already valid successor lemma.
theorem shiftExample : Iter 1 2 1 ∧ ¬ Iter 2 2 1 ∧ Iter 2 3 1 := by
  simp [iterIff]

-- The least possible maximum of a chain of k strict edges is k
-- (the weight at the first vertex can be chosen to be zero).
theorem chainBound (w : Nat → Nat) (k : Nat)
    (edges : ∀ i, i < k → w i + 1 ≤ w (i+1)) : w 0 + k ≤ w k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have prior := ih (fun i hi => edges i (by omega))
    have last := edges k (by omega)
    omega

theorem chainAttained (k : Nat) :
    ∃ w : Nat → Nat, w 0 = 0 ∧ w k = k ∧ ∀ i, i < k → w i + 1 ≤ w (i+1) :=
  ⟨id, rfl, rfl, fun _ _ => Nat.le_refl _⟩

theorem fixedExclusion (base theta k : Nat) (long : theta ≤ base + k) :
    ¬ ∃ cap, cap < theta ∧ Iter base cap k := by
  rintro ⟨cap, hcap, step⟩
  have need := (iterIff base cap k).mp step
  omega

-- A zero-weight alias cycle is allowed. Adding one positive edge is fatal.
theorem badJoin (a b : Nat) : ¬ (a + 1 ≤ b ∧ b ≤ a) := by omega

end Feasnum.RangeAudit
