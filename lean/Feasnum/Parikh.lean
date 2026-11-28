import Init

namespace Feasnum.Parikh

private theorem missed (xs : List Nat) (h : xs.length < m) : ∃ c < m, c ∉ xs := by
  classical
  apply Classical.byContradiction
  intro hn
  have inc : List.range m ⊆ xs := by
    intro c hc
    apply Classical.byContradiction
    intro hnot
    exact hn ⟨c, List.mem_range.mp hc, hnot⟩
  have := List.nodup_range.length_le_of_subset inc
  simp at this
  omega

structure SuccessorCut (xs : List Nat) (m c : Nat) : Prop where
  zero : 0 ≤ c
  excludes : ¬ m ≤ c
  downward : ∀ x y, x ≤ c → y ≤ x → y ≤ c
  closed : ∀ x ∈ xs, x ≤ c → x + 1 ≤ c

theorem missed_point (xs : List Nat) (h : xs.length < m) :
    ∃ c < m, SuccessorCut xs m c := by
  obtain ⟨c, hc, hm⟩ := missed xs h
  refine ⟨c, hc, Nat.zero_le _, by omega, fun _ _ h₁ h₂ => Nat.le_trans h₂ h₁, ?_⟩
  intro x hx hxc
  have : x ≠ c := fun e => hm (e ▸ hx)
  omega

def threshold (i : Nat) := 2 ^ (2 ^ i)

theorem threshold_square (i) : threshold (i+1) = threshold i * threshold i := by
  simp [threshold, Nat.pow_succ, Nat.mul_two, Nat.pow_add]

theorem threshold_ge_two (i) : 2 ≤ threshold i := by
  exact Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (Nat.two_pow_pos i))

theorem threshold_mono {i j : Nat} (h : i ≤ j) : threshold i ≤ threshold j :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

inductive Operation where | succ | add | mul
deriving DecidableEq

structure Instance where
  op : Operation
  x : Nat
  y : Nat

def Instance.output (p : Instance) := match p.op with
  | .succ => p.x + 1
  | .add => p.x + p.y
  | .mul => p.x * p.y

def Instance.closedAt (p : Instance) (a : Nat) :=
  p.x < a → (p.op ≠ .succ → p.y < a) → p.output < a

private theorem output_lt_square (p : Instance) (ha : 2 ≤ a)
    (hx : p.x < a) (hy : p.op ≠ .succ → p.y < a) : p.output < a*a := by
  obtain ⟨op,x,y⟩ := p
  cases op <;> simp_all [Instance.output]
  all_goals first
    | exact Nat.mul_lt_mul_of_lt_of_le hx (by omega) (by omega)
    | have := Nat.mul_le_mul_left a ha
      omega
    | exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hx))
        (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

structure IntervalCut (ps : List Instance) (m a : Nat) : Prop where
  zero : 0 < a
  one : 1 < a
  excludes : ¬ m < a
  downward : ∀ x y, x < a → y ≤ x → y < a
  closed : ∀ p ∈ ps, p.closedAt a

private def InBand (i x : Nat) := threshold i ≤ x ∧ x < threshold (i+1)

private theorem band_unique (h : InBand i x) (g : InBand j x) : i = j := by
  obtain ⟨hi,hi'⟩ := h
  obtain ⟨hj,hj'⟩ := g
  by_cases ij : i < j
  · have : threshold (i+1) ≤ threshold j := threshold_mono ij
    omega
  by_cases ji : j < i
  · have : threshold (j+1) ≤ threshold i := threshold_mono ji
    omega
  omega

theorem interval_countermodel (ps : List Instance) (h : threshold ps.length < m) :
    ∃ i ≤ ps.length, IntervalCut ps m (threshold i) := by
  classical
  let band (x : Nat) := if h : ∃ i, InBand i x then h.choose else 0
  obtain ⟨i, hi, absent⟩ := missed (ps.map (fun p => band p.output))
    (m := ps.length+1) (by simp)
  have hi' : i ≤ ps.length := by omega
  have lo := threshold_ge_two i
  have top := threshold_mono hi'
  refine ⟨i, hi', ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
  · intro x y hx hy
    omega
  · intro p hp hx hy
    have hb := output_lt_square p lo hx hy
    rw [← threshold_square] at hb
    apply Nat.lt_of_not_ge
    intro esc
    have b : InBand i p.output := ⟨esc,hb⟩
    have ex : ∃ j, InBand j p.output := ⟨i,b⟩
    have eq : band p.output = i := by
      simp only [band, dite_eq_left ex]
      exact band_unique ex.choose_spec b
    exact absent (eq ▸ List.mem_map_of_mem (f := fun q => band q.output) hp)

-- The largest number of copies after b unit eliminations.
def sylvester : Nat → Nat
  | 0 => 1
  | b+1 => sylvester b * (sylvester b + 1)

theorem sylvester_four : sylvester 4 = 1806 ∧ 2^10 < sylvester 4 := by decide

private theorem sylvester_step (b) : sylvester b ≤ sylvester (b+1) := by
  simp [sylvester, Nat.mul_add]

private theorem sylvester_mono {a b} (h : a ≤ b) : sylvester a ≤ sylvester b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (sylvester_step _)

private theorem grouped (b q) :
    sylvester b + q * (sylvester b * sylvester b) ≤ sylvester (b+q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := sylvester_mono (Nat.le_add_right b q)
    have h' := Nat.mul_le_mul h h
    simpa [Nat.succ_mul, sylvester, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using Nat.add_le_add ih h'

def copies (d : Nat) : List Nat → Nat
  | [] => d
  | q :: qs => copies (d * (1 + q*d)) qs

theorem copies_le (qs : List Nat) (h : d ≤ sylvester b) :
    copies d qs ≤ sylvester (b + qs.sum) := by
  induction qs generalizing d b with
  | nil => simpa [copies] using h
  | cons q qs ih =>
    have step := Nat.le_trans (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_left q h) 1))
      (by simpa [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using grouped b q)
    simpa [copies, Nat.add_assoc] using ih step

-- Enumerate all top-rank budgets up to k. Including unused lower capacity
-- makes monotonicity explicit and admits pruning/repeated witnesses.
def maxUp (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (maxUp f n) (f (n+1))

private theorem le_maxUp (f : Nat → Nat) (h : b ≤ k) : f b ≤ maxUp f k := by
  induction h with
  | refl => cases b <;> first | exact Nat.le_refl _ | exact Nat.le_max_right ..
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left ..)

def W : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, k => maxUp (fun b => sylvester b * W r ((k-b)*sylvester b)) k

private theorem maxUp_le {f : Nat → Nat} (h : ∀ i ≤ k, f i ≤ v) : maxUp f k ≤ v := by
  induction k with
  | zero => exact h 0 (by omega)
  | succ k ih => exact Nat.max_le.mpr ⟨ih (fun i hi => h i (by omega)), h _ (by omega)⟩

theorem W_zero (r) : W r 0 = 1 := by induction r <;> simp [W,maxUp,sylvester, *]

theorem W_one (k) : W 1 k = sylvester k := by
  apply Nat.le_antisymm
  · apply maxUp_le
    intro i hi
    simpa [W] using sylvester_mono hi
  · simpa [W] using le_maxUp (fun b => sylvester b * W 0 ((k-b)*sylvester b)) (Nat.le_refl k)

theorem W_mono (r) {a b} (h : a ≤ b) : W r a ≤ W r b := by
  induction r generalizing a b with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    apply maxUp_le
    intro i hi
    have inc := ih (Nat.mul_le_mul_right (sylvester i) (Nat.sub_le_sub_right h i))
    exact Nat.le_trans (Nat.mul_le_mul_left _ inc)
      (le_maxUp (fun j => sylvester j * W r ((b-j)*sylvester j)) (Nat.le_trans hi h))

/-- Numerical leaf accounting for an elimination trace. A round records actual groups,
    surviving critical leaves and ordinary marked leaves, permitting pruning. -/
inductive Elimination : Nat → Nat → Nat → Nat → Prop where
  | done : Elimination r 0 n n
  | round (groups : List Nat) (pos : 0 < groups.sum) (budget : groups.sum ≤ k)
      (hc : k' ≤ (k-groups.sum) * copies 1 groups) (hn : n' ≤ n * copies 1 groups)
      (rest : Elimination r k' n' out) : Elimination (r+1) k n out

theorem leaf_copying (run : Elimination r k n out) : out ≤ n * W r k := by
  induction run with
  | done => simp [W_zero]
  | @round k0 _ _ n0 rank _ gs _ hb hc hn rest ih =>
    have d : copies 1 gs ≤ sylvester gs.sum := by simpa using copies_le gs (b := 0) (by decide : 1 ≤ sylvester 0)
    have c := Nat.le_trans hc (Nat.mul_le_mul_left _ d)
    have t := Nat.mul_le_mul (Nat.le_trans hn (Nat.mul_le_mul_left _ d)) (W_mono rank c)
    exact Nat.le_trans ih (Nat.le_trans (by simpa [Nat.mul_assoc] using t)
      (Nat.mul_le_mul_left _ (le_maxUp (fun b => sylvester b * W rank ((k0 - b)*sylvester b)) hb)))

theorem parikh_22a (run : Elimination r k n xs.length) (h : n * W r k < m) :
    ∃ c < m, SuccessorCut xs m c := missed_point xs (Nat.lt_of_le_of_lt (leaf_copying run) h)

theorem parikh_22b (run : Elimination r k n ps.length) (h : threshold (n * W r k) < m) :
    ∃ i ≤ ps.length, IntervalCut ps m (threshold i) :=
  interval_countermodel ps (Nat.lt_of_le_of_lt (threshold_mono (leaf_copying run)) h)

/-- Ground conservation, with an F-independent conclusion P. The premise
    can in particular be the soundness result for a grounded derivation. -/
theorem ground_conservation_22a {xs : List Nat} {P : Prop} (run : Elimination r k n xs.length) (h : n * W r k < m)
    (derive : ∀ F : Nat → Prop, F 0 → ¬ F m → (∀ x y, F x → y ≤ x → F y) →
      (∀ x ∈ xs, F x → F (x+1)) → P) : P := by
  obtain ⟨c,_,cut⟩ := parikh_22a run h
  exact derive (· ≤ c) cut.zero cut.excludes cut.downward cut.closed

theorem ground_conservation_22b {ps : List Instance} {P : Prop} (run : Elimination r k n ps.length) (h : threshold (n * W r k) < m)
    (derive : ∀ F : Nat → Prop, F 0 → F 1 → ¬ F m → (∀ x y, F x → y ≤ x → F y) →
      (∀ p ∈ ps, F p.x → (p.op ≠ .succ → F p.y) → F p.output) → P) : P := by
  obtain ⟨i,_,cut⟩ := parikh_22b run h
  exact derive (· < threshold i) cut.zero cut.one cut.excludes cut.downward cut.closed

namespace Teeth

theorem printed_intervals_omit_zero (i) : ¬ ∃ j < i, InBand j 0 := by
  rintro ⟨j, _, h, _⟩
  have := threshold_ge_two j
  omega

theorem zero_charge_refutation : ¬ ∃ F : Nat → Prop,
    F 0 ∧ (F 0 → F 1) ∧ (F 1 → F 2) ∧ (F 2 → F 3) ∧ ¬ F 3 := by
  rintro ⟨_, z, a, b, c, h⟩
  exact h (c (b (a z)))

/-- The sequent stands for F(x+a) → F(x+b), under the closed universal
    jump hypotheses in H. Indices count unfolded successor leaves and
    charged instantiations. Addition of numeral offsets is normalized. -/
inductive Jump : List Nat → Nat → Nat → Nat → Nat → Type where
  | succ (a) : Jump H a (a+1) 1 0
  | inst (h : j ∈ H) (a) : Jump H a (a+j) 0 1
  | trans : Jump H a b n k → Jump H b c n' k' → Jump H a c (n+n') (k+k')
  | lemmaUse : Jump H 0 j n k → Jump (j::H) a b n' k' → Jump H a b (n+n') (k+k')

theorem jump_sound (d : Jump H a b n k) (F : Nat → Prop)
    (s : ∀ x, F x → F (x+1)) (h : ∀ j ∈ H, ∀ x, F x → F (x+j)) :
    ∀ x, F (x+a) → F (x+b) := by
  induction d with
  | succ a => intro x hx; exact s _ hx
  | inst hj a => intro x hx; simpa [Nat.add_assoc] using h _ hj (x+a) hx
  | trans _ _ ih jh => intro x hx; exact jh h x (ih h x hx)
  | lemmaUse _ _ ih jh =>
    apply jh
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · simpa using ih h
    · exact h _ hj

def doubling (h : Nat) : Jump [] 0 (2^h) 1 (2*h) := by
  induction h with
  | zero => exact .succ 0
  | succ h ih =>
    let j := 2^h
    have hj : j ∈ [j] := .head _
    have first : Jump [j] 0 j 0 1 := by simpa using Jump.inst hj 0
    have step := Jump.lemmaUse ih (Jump.trans first (Jump.inst hj j))
    simpa [j,Nat.pow_succ,Nat.mul_two,Nat.mul_succ] using step

def finalUse (h : Nat) : Jump [] 0 (2^h) 1 (2*h+1) := by
  simpa using Jump.lemmaUse (doubling h) (Jump.inst (show 2^h ∈ [2^h] from .head _) 0)

/-- The only instantiation matrix in Jump is F(x) → F(x+j). -/
def matrixQuantifiers : Jump H a b n k → Nat
  | .succ _ | .inst _ _ => 0
  | .trans d e | .lemmaUse d e => max (matrixQuantifiers d) (matrixQuantifiers e)

theorem qf_matrices (d : Jump H a b n k) : matrixQuantifiers d = 0 := by
  induction d <;> simp [matrixQuantifiers, *]

theorem zero_charge_witness :
    Nonempty (Jump [] 0 3 3 0) ∧ 3 * (0*(0+1)/2) < 3 ∧ threshold 0 < 3 :=
  ⟨⟨.trans (.succ 0) (.trans (.succ 1) (.succ 2))⟩,by decide,by decide⟩

theorem rank_zero_witness : ∃ d : Jump [] 0 128 1 15,
    matrixQuantifiers d = 0 ∧ 1 * (15*(15+1)/2) < 128 :=
  ⟨finalUse 7,qf_matrices _,by decide⟩

end Teeth
end Feasnum.Parikh
