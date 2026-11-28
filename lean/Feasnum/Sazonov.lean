import Init

namespace Feasnum.Sazonov

inductive Term where
  | var (i : Nat) | zero | one | add (s t : Term) | log (t : Term)
deriving DecidableEq, Repr

inductive Rel where | eq | le
deriving DecidableEq, Repr

/-- Classical one-sided sequents use negation normal form. -/
inductive Form where
  | lit (sign : Bool) (r : Rel) (s t : Term)
  | bot | top | conj (a b : Form) | disj (a b : Form) | all (a : Form) | ex (a : Form)
deriving DecidableEq, Repr

def Form.neg : Form → Form
  | .lit p r s t => .lit (!p) r s t
  | .bot => .top | .top => .bot
  | .conj a b => .disj a.neg b.neg | .disj a b => .conj a.neg b.neg
  | .all a => .ex a.neg | .ex a => .all a.neg

def push (a : α) (ρ : Nat → α) : Nat → α
  | 0 => a | n+1 => ρ n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i | .zero => .zero | .one => .one
  | .add s t => .add (s.sub σ) (t.sub σ) | .log t => .log (t.sub σ)

def shift (t : Term) := t.sub (fun i => .var (i+1))
def liftSub (σ : Nat → Term) := push (.var 0) (fun i => shift (σ i))

def Form.sub (σ : Nat → Term) : Form → Form
  | .lit p r s t => .lit p r (s.sub σ) (t.sub σ)
  | .bot => .bot | .top => .top
  | .conj a b => .conj (a.sub σ) (b.sub σ) | .disj a b => .disj (a.sub σ) (b.sub σ)
  | .all a => .all (a.sub (liftSub σ)) | .ex a => .ex (a.sub (liftSub σ))

def inst (a : Form) (t : Term) := a.sub (push t .var)
def raise (a : Form) := a.sub (fun i => .var (i+1))

def nu : Nat → Term | 0 => .zero | n+1 => .add (nu n) .one
abbrev eqF := Form.lit true Rel.eq
abbrev leF := Form.lit true Rel.le
def nz (t : Term) := (eqF t .zero).neg
def ltF (s t : Term) := Form.conj (leF s t) (eqF s t).neg
def imp (a b : Form) := Form.disj a.neg b
def twice (x : Term) := Term.add x x
def next (x : Term) := Term.add x .one
def ll (x : Term) := Term.log (.log x)
def M (t : Term) := Form.ex (.conj (nz (.var 0)) (leF (shift t) (.log (.var 0))))
def S (t : Term) := Form.ex (leF (shift t) (ll (.var 0)))

inductive Base where
  | log0 | log1 | refl | trans | antisym | doub | nzDbl | logMono | logLe
  | succLe | succNz | addZeroR | addZeroL | addSucc
deriving DecidableEq, Repr

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev z := Term.var 2

def Base.sentence : Base → Form
  | .log0 => eqF (.log .zero) .zero
  | .log1 => eqF (.log .one) .zero
  | .refl => .all (leF x x)
  | .trans => .all (.all (.all (imp (.conj (leF z y) (leF y x)) (leF z x))))
  | .antisym => .all (.all (imp (.conj (leF y x) (leF x y)) (eqF y x)))
  | .doub => .all (.all (imp (.conj (nz x) (leF y (.log x))) (leF (next y) (.log (twice x)))))
  | .nzDbl => .all (imp (nz x) (nz (twice x)))
  | .logMono => .all (.all (imp (leF y x) (leF (.log y) (.log x))))
  | .logLe => .all (leF (.log x) x)
  | .succLe => .all (leF x (next x))
  | .succNz => .all (nz (next x))
  | .addZeroR => .all (eqF (.add x .zero) x)
  | .addZeroL => .all (eqF (.add .zero x) x)
  | .addSucc => .all (.all (eqF (.add y (next x)) (next (.add y x))))

def FEAS₀ := [Base.log0, .log1, .refl, .trans, .antisym, .doub, .nzDbl, .logMono,
  .logLe, .succLe, .succNz, .addZeroR, .addZeroL, .addSucc].map Base.sentence
def MainAxiom := Form.all (ltF (ll x) (nu 10))
def FEAS := FEAS₀ ++ [MainAxiom]

/-- Value and counts in the expanded tree. ops counts both unary and binary nodes. -/
structure V where
  val : Nat
  leaves : Nat
  ops : Nat

def atom (n : Nat) : V := ⟨n,1,0⟩
def origin (_ : Nat) := atom 0

def Term.den (ρ : Nat → V) : Term → V
  | .var i => ρ i | .zero => atom 0 | .one => atom 1
  | .add s t => let a := s.den ρ; let b := t.den ρ
                 ⟨a.val+b.val, a.leaves+b.leaves, a.ops+b.ops+1⟩
  | .log t => let a := t.den ρ; ⟨a.val.log2,a.leaves,a.ops+1⟩

inductive Metric where | leaf | ast | infixSize

def V.size (m : Metric) (v : V) := match m with
  | .leaf => v.leaves | .ast => v.leaves + v.ops | .infixSize => v.leaves + 3*v.ops

private theorem counts (t : Term) :
    (t.den origin).val ≤ (t.den origin).leaves ∧
    (t.den origin).leaves ≤ (t.den origin).ops + 1 := by
  induction t with
  | log t ih => have := Nat.log2_le_self (t.den origin).val; simp only [Term.den]; omega
  | add s t hs ht => simp only [Term.den]; omega
  | _ => simp [Term.den, origin, atom]

private theorem den_sub (t : Term) (σ : Nat → Term) (ρ) :
    (t.sub σ).den ρ = t.den (fun i => (σ i).den ρ) := by
  induction t <;> simp [Term.sub, Term.den, *]

private theorem den_lift (σ : Nat → Term) (v : V) (ρ) :
    (fun i => (liftSub σ i).den (push v ρ)) = push v (fun i => (σ i).den ρ) := by
  funext i
  cases i <;> simp [liftSub,push,shift,den_sub,Term.den]

def Form.width (m : Metric) (ρ : Nat → V) : Form → Nat
  | .lit _ _ s t => max ((s.den ρ).size m) ((t.den ρ).size m)
  | .bot | .top => 0
  | .conj a b | .disj a b => max (a.width m ρ) (b.width m ρ)
  | .all a | .ex a => a.width m (push (atom 0) ρ)

private theorem width_sub (a : Form) (σ ρ m) :
    (a.sub σ).width m ρ = a.width m (fun i => (σ i).den ρ) := by
  induction a generalizing σ ρ <;> simp [Form.sub,Form.width,den_sub, *,den_lift]

def literal (p : Bool) (r : Rel) (s t : Nat) : Prop :=
  let a := match r with | .eq => s=t | .le => s≤t
  if p then a else ¬ a

def Truth (ρ : Nat → V) : Form → Prop
  | .lit p r s t => literal p r (s.den ρ).val (t.den ρ).val
  | .bot => False | .top => True
  | .conj a b => Truth ρ a ∧ Truth ρ b | .disj a b => Truth ρ a ∨ Truth ρ b
  | .all a => ∀ n, Truth (push (atom n) ρ) a
  | .ex a => ∃ n, Truth (push (atom n) ρ) a

private theorem doub_nat (a b : Nat) (h : b ≠ 0) (g : a ≤ b.log2) :
    a+1 ≤ (b+b).log2 := by rw [← Nat.two_mul, Nat.log2_two_mul h]; omega

private theorem mono_log {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by omega
  exact (Nat.le_log2 hb).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

theorem base_sound (a : Base) (ρ) : Truth ρ a.sentence := by
  cases a <;> simp [Base.sentence,imp,nz,Form.neg,Truth,literal,next,twice,
    Term.den,push,atom] <;> first
    | exact Nat.log2_le_self
    | exact fun _ _ => Classical.or_iff_not_imp_left.mpr (by intros; apply mono_log; omega)
    | (intros; first | exact Or.inr (by omega) | omega)
    | (intro a b; by_cases h : b = 0 <;> by_cases g : a ≤ b.log2 <;>
        simp_all [doub_nat])

#guard FEAS₀.length == 14

theorem feas0_nat_sound (h : a ∈ FEAS₀) (ρ) : Truth ρ a := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact base_sound i ρ

/-- Witness semantics for one-sided LK. Strong universals can be accepted immediately.
    Weak existential steps pay for both the witness and its displayed matrix. -/
def Approx (m : Metric) (B : Nat) (ρ : Nat → V) : Form → Prop
  | .lit p r s t => literal p r (s.den ρ).val (t.den ρ).val
  | .bot => False | .top | .all _ => True
  | .conj a b => Approx m B ρ a ∧ Approx m B ρ b
  | .disj a b => Approx m B ρ a ∨ Approx m B ρ b
  | .ex a => ∃ t : Term, let v := t.den origin
             v.size m ≤ B ∧ a.width m (push v ρ) ≤ B ∧ Approx m B (push v ρ) a

private theorem approx_sub (a : Form) (σ ρ m B) :
    Approx m B ρ (a.sub σ) ↔ Approx m B (fun i => (σ i).den ρ) a := by
  induction a generalizing σ ρ <;> simp [Form.sub,Approx,den_sub,width_sub, *,den_lift]

private theorem inst_env (t : Term) : (fun i => (push t .var i).den origin) =
    push (t.den origin) origin := by funext i; cases i <;> rfl

def seqSize (Γ : List Form) (m : Metric) :=
  (Γ.map (Form.width m origin)).foldr max 0

private theorem member_size {a : Form} (h : a ∈ Γ) : a.width m origin ≤ seqSize Γ m := by
  induction Γ with
  | nil => contradiction
  | cons b bs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst b; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

/-- Structural and logical unary rules, with reusable side context (implicit contraction). -/
inductive Unary : List Form → List Form → Type where
  | weak (inc : Δ ⊆ Γ) : Unary Γ Δ
  | disj (h : Form.disj a b ∈ Γ) : Unary Γ (a :: b :: Γ)
  | witness (t : Term) (h : Form.ex a ∈ Γ) : Unary Γ (inst a t :: Γ)
  | eigen (h : Form.all a ∈ Γ) : Unary Γ (a :: Γ.map raise)

inductive Binary (cuts : Bool) : List Form → List Form → List Form → Type where
  | conj (h : Form.conj a b ∈ Γ) : Binary cuts Γ (a :: Γ) (b :: Γ)
  | cut (enabled : cuts = true) (a : Form) : Binary cuts Γ (a :: Γ) (a.neg :: Γ)
  /-- Atomic equality replacement in an arbitrary two-term literal context. -/
  | replace (p : Bool) (r : Rel) (u v s t : Term)
      (h : Form.lit p r (u.sub (push t .var)) (v.sub (push t .var)) ∈ Γ) :
      Binary cuts Γ (eqF s t :: Γ) (.lit p r (u.sub (push s .var)) (v.sub (push s .var)) :: Γ)

inductive Initial (Γ : List Form) : Type where
  | top (h : Form.top ∈ Γ)
  | id (p r s t) (h : Form.lit p r s t ∈ Γ) (g : Form.lit (!p) r s t ∈ Γ)
  | refl (s : Term) (h : eqF s s ∈ Γ)

inductive LK (cuts : Bool) : List Form → Type where
  | init (h : Initial Γ) : LK cuts Γ
  | one (rule : Unary Γ Δ) (d : LK cuts Δ) : LK cuts Γ
  | two (rule : Binary cuts Γ Δ Θ) (d : LK cuts Δ) (e : LK cuts Θ) : LK cuts Γ

def LK.size {Γ} (m : Metric) : LK c Γ → Nat
  | .init _ => seqSize Γ m
  | .one r d => max (seqSize Γ m) (max (match r with
      | .witness t _ => (t.den origin).size m | _ => 0) (d.size m))
  | .two _ d e => max (seqSize Γ m) (max (d.size m) (e.size m))

abbrev maxLeafSize {Γ} (d : LK c Γ) := d.size .leaf
abbrev maxAstSize {Γ} (d : LK c Γ) := d.size .ast
abbrev maxInfixSize {Γ} (d : LK c Γ) := d.size .infixSize

private theorem root_le (d : LK c Γ) : seqSize Γ m ≤ d.size m := by
  cases d <;> first | exact Nat.le_refl _ | exact Nat.le_max_left ..

private def Sat (m : Metric) (B : Nat) (Γ : List Form) := ∃ a ∈ Γ, Approx m B origin a

private theorem cons_sat : Sat m B (a::Γ) ↔ Approx m B origin a ∨ Sat m B Γ := by
  simp [Sat,List.mem_cons,or_and_right,exists_or]

private theorem den_val_congr (u : Term) {ρ τ : Nat → V} (h : ∀ i, (ρ i).val = (τ i).val) :
    (u.den ρ).val = (u.den τ).val := by induction u <;> simp [Term.den, *]

private theorem replace_val (u s t : Term) (h : (s.den origin).val = (t.den origin).val) :
    ((u.sub (push s .var)).den origin).val = ((u.sub (push t .var)).den origin).val := by
  rw [den_sub,den_sub]
  apply den_val_congr
  intro i
  cases i <;> simp [push,h]

private theorem lk_witness_sound (d : LK false Γ) (bound : d.size m ≤ B) : Sat m B Γ := by
  induction d with
  | init ax =>
    cases ax with
    | top h => exact ⟨_, h, True.intro⟩
    | refl s h => exact ⟨_, h, Eq.refl _⟩
    | id p r s t h g =>
      by_cases l : literal p r (s.den origin).val (t.den origin).val
      · exact ⟨_,h,l⟩
      · refine ⟨_,g,?_⟩
        cases p <;> simp_all [Approx,literal]
  | one rule d ih =>
    obtain ⟨_,hw,hd⟩ := (Nat.max_le.mp bound).imp_right Nat.max_le.mp
    have sat := ih hd
    cases rule with
    | weak inc => obtain ⟨a,ha,ht⟩ := sat; exact ⟨a,inc ha,ht⟩
    | disj h =>
      rw [cons_sat,cons_sat] at sat
      rcases sat with l | r | rest
      · exact ⟨_,h,Or.inl l⟩
      · exact ⟨_,h,Or.inr r⟩
      · exact rest
    | eigen h => exact ⟨_,h,True.intro⟩
    | witness t h =>
      rcases cons_sat.mp sat with hit | rest
      · have width := Nat.le_trans (member_size (List.mem_cons_self ..)) (Nat.le_trans (root_le d) hd)
        simp only [inst,width_sub,inst_env] at width
        exact ⟨_,h,t,hw,width,by simpa [inst,approx_sub,inst_env] using hit⟩
      · exact rest
  | two rule d e ih jh =>
    obtain ⟨_,hd,he⟩ := (Nat.max_le.mp bound).imp_right Nat.max_le.mp
    have l := ih hd
    have r := jh he
    cases rule with
    | cut h => contradiction
    | conj h =>
      rcases cons_sat.mp l with a | rest
      · rcases cons_sat.mp r with b | rest
        · exact ⟨_,h,a,b⟩
        · exact rest
      · exact rest
    | replace p rel u v s t h =>
      rcases cons_sat.mp l with eq | rest
      · rcases cons_sat.mp r with lit | rest
        · refine ⟨_,h,?_⟩
          simpa only [Approx,replace_val u s t eq,replace_val v s t eq] using lit
        · exact rest
      · exact rest


private theorem truth_congr (a : Form) {ρ τ : Nat → V} (h : ∀ i, (ρ i).val = (τ i).val) :
    Truth ρ a ↔ Truth τ a := by
  induction a generalizing ρ τ with
  | lit p r s t => simp [Truth,den_val_congr s h,den_val_congr t h]
  | all a ih | ex a ih =>
    have hp (n) : ∀ i, (push (atom n) ρ i).val = (push (atom n) τ i).val := by
      intro i; cases i <;> simp [push,h]
    simp only [Truth,ih (hp _)]
  | conj _ _ ih jh => exact and_congr (ih h) (jh h)
  | disj _ _ ih jh => exact or_congr (ih h) (jh h)
  | _ => rfl

private theorem truth_neg (a : Form) (ρ) : Truth ρ a.neg ↔ ¬ Truth ρ a := by
  classical
  induction a generalizing ρ with
  | lit p r s t => cases p <;> simp [Form.neg,Truth,literal]
  | _ => simp_all [Form.neg,Truth,not_and,Classical.not_forall,Classical.or_iff_not_imp_left]

private def Weak : Form → Prop
  | .all _ => False | .ex a => Weak a
  | .conj a b | .disj a b => Weak a ∧ Weak b
  | _ => True

private theorem approx_truth (a : Form) (w : Weak a) (h : Approx m B ρ a) : Truth ρ a := by
  induction a generalizing ρ with
  | all => contradiction
  | ex a ih =>
    obtain ⟨t,_,_,ht⟩ := h
    refine ⟨(t.den origin).val, (truth_congr a ?_).mp (ih w ht)⟩
    intro i; cases i <;> rfl
  | conj a b ih jh => exact ⟨ih w.1 h.1,jh w.2 h.2⟩
  | disj a b ih jh => exact h.elim (fun ha => Or.inl (ih w.1 ha)) (fun hb => Or.inr (jh w.2 hb))
  | _ => exact h

private theorem base_no_witness (a : Base) : ¬ Approx m B ρ a.sentence.neg := by
  intro h
  have w : Weak a.sentence.neg := by cases a <;> simp [Base.sentence,imp,nz,Form.neg,Weak]
  exact (truth_neg _ _).mp (approx_truth _ w h) (base_sound a ρ)

private theorem den_nu (n) (ρ) : ((nu n).den ρ).val = n := by
  induction n <;> simp [nu,Term.den,atom, *]

private theorem le_log {k v : Nat} (hk : 0 < k) : k ≤ v.log2 ↔ 2^k ≤ v := by
  cases v with
  | zero => simp [Nat.not_le.mpr hk]
  | succ v => exact Nat.le_log2 (Nat.succ_ne_zero v)

set_option exponentiation.threshold 1030 in
theorem main_cutoff (v : Nat) : v.log2.log2 < 10 ↔ v < 2^1024 := by
  have h : 10 ≤ v.log2.log2 ↔ 2^1024 ≤ v :=
    (le_log (by decide)).trans (le_log (by decide : 0 < 1024))
  simpa only [Nat.not_le] using not_congr h

private theorem main_witness (h : Approx m B origin MainAxiom.neg) :
    ∃ t : Term, 2^1024 ≤ (t.den origin).val ∧ ((ll t).den origin).size m ≤ B := by
  obtain ⟨t,_,hw,bad⟩ := h
  refine ⟨t,?_,?_⟩
  · have big : 10 ≤ (t.den origin).val.log2.log2 := by
      simp [Approx, Form.neg,ltF,literal,Term.den,push,ll,den_nu] at bad
      omega
    exact Nat.le_of_not_gt (fun small => (Nat.not_lt.mpr big) ((main_cutoff _).mpr small))
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) hw)

abbrev FromFEAS (cuts : Bool) (a : Form) := LK cuts (a :: FEAS.map Form.neg)

private theorem extract_goal (d : FromFEAS false a) (m : Metric) :
    Approx m (d.size m) origin a ∨
    ∃ t : Term, 2^1024 ≤ (t.den origin).val ∧ ((ll t).den origin).size m ≤ d.size m := by
  rcases cons_sat.mp (lk_witness_sound d (Nat.le_refl _)) with good | ⟨_,hf,ht⟩
  · exact Or.inl good
  · obtain ⟨f,hmem,rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hmem with old | main
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp old
      exact False.elim (base_no_witness i ht)
    · simp at main
      subst f
      exact Or.inr (main_witness ht)

set_option exponentiation.threshold 1030 in
theorem feas_metatheorem (d : FromFEAS false .bot) :
    2^1024 ≤ maxLeafSize d ∧ 2^1025 + 1 ≤ maxAstSize d ∧ 4 * 2^1024 + 3 ≤ maxInfixSize d := by
  have big (m) := (extract_goal d m).resolve_left id
  obtain ⟨t,h,sz⟩ := big .leaf
  obtain ⟨u,g,az⟩ := big .ast
  obtain ⟨v,f,iz⟩ := big .infixSize
  have ht := counts t
  have hu := counts u
  have hv := counts v
  change (t.den origin).leaves ≤ maxLeafSize d at sz
  change (u.den origin).leaves + ((u.den origin).ops+1+1) ≤ maxAstSize d at az
  change (v.den origin).leaves + 3*((v.den origin).ops+1+1) ≤ maxInfixSize d at iz
  rw [show (2:Nat)^1025 = 2^1024 * 2 from Nat.pow_succ ..]
  omega

private theorem shift_nu (n) : shift (nu n) = nu n := by
  induction n with
  | zero => rfl
  | succ n ih => change Term.add (shift (nu n)) .one = _; rw [ih]; rfl

theorem m_numeral_lower_bound (d : FromFEAS false (M (nu n))) (_hn : 1 ≤ n) (hn : n ≤ 1024) :
    2^n ≤ maxLeafSize d := by
  rcases extract_goal d .leaf with ⟨t,hw,_,nz',le'⟩ | ⟨t,h,sz⟩
  · simp only [Approx,literal,Term.den,push,shift_nu,den_nu,ite_true] at nz' le'
    exact Nat.le_trans ((Nat.le_log2 nz').mp le') (Nat.le_trans (counts t).1 hw)
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hn) (Nat.le_trans h (Nat.le_trans (counts t).1 sz))


-- Macros build ordinary rule trees. Membership search only follows list constructors.
local macro "memberF" : tactic => `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)
local macro "witnessF " q:term " with " t:term : tactic =>
  `(tactic| refine LK.one (.witness $t (show $q ∈ _ from by memberF)) ?_)
local macro "openF " q:term : tactic =>
  `(tactic| refine LK.one (.disj (show $q ∈ _ from by memberF)) ?_)
local macro "eigenF " q:term : tactic =>
  `(tactic| refine LK.one (.eigen (show $q ∈ _ from by memberF)) ?_)
local macro "splitF " q:term : tactic =>
  `(tactic| refine LK.two (.conj (show $q ∈ _ from by memberF)) ?_ ?_)
local macro "identityF " p:term:max r:term:max s:term:max t:term:max : tactic =>
  `(tactic| exact LK.init (.id $p $r $s $t (by memberF) (by memberF)))

private def zeroLeLogOne : LK c (leF .zero (.log .one) :: FEAS.map Form.neg) := by
  refine LK.two (.replace true .le x (.log .one) (.log .one) .zero (by memberF)) ?_ ?_
  · identityF true .eq (.log .one) .zero
  · witnessF Base.refl.sentence.neg with (.log .one)
    identityF true .le (.log .one) (.log .one)

def s_zero : FromFEAS c (S .zero) := by
  witnessF (S .zero) with .zero
  refine LK.two (.replace true .le x (ll .zero) (.log .zero) .zero (by memberF)) ?_ ?_
  · identityF true .eq (.log .zero) .zero
  · refine LK.two (.replace true .le (.log x) (ll .zero) (.log .zero) .zero (by memberF)) ?_ ?_
    · identityF true .eq (.log .zero) .zero
    · witnessF Base.refl.sentence.neg with (ll .zero)
      identityF true .le (ll .zero) (ll .zero)

def m_zero : FromFEAS c (M .zero) := by
  witnessF (M .zero) with .one
  splitF (Form.conj (nz .one) (leF .zero (.log .one)))
  · refine LK.two (.replace false .eq x .zero (next .zero) .one (by memberF)) ?_ ?_
    · witnessF Base.addZeroL.sentence.neg with .one
      identityF true .eq (next .zero) .one
    · witnessF Base.succNz.sentence.neg with .zero
      identityF false .eq (next .zero) .zero
  · apply LK.one (.weak _) zeroLeLogOne
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · memberF
    · exact .tail _ (.tail _ (.tail _ hf))

def not_s_ten : FromFEAS c (S (nu 10)).neg := by
  eigenF (S (nu 10)).neg
  witnessF MainAxiom.neg with x
  openF (ltF (ll x) (nu 10)).neg
  witnessF Base.antisym.sentence.neg with (ll x)
  witnessF (Form.ex (imp (.conj (leF (ll y) x) (leF x (ll y))) (eqF (ll y) x)).neg) with (nu 10)
  splitF (Form.conj (.conj (leF (ll x) (nu 10)) (leF (nu 10) (ll x))) (eqF (ll x) (nu 10)).neg)
  · splitF (Form.conj (leF (ll x) (nu 10)) (leF (nu 10) (ll x)))
    · identityF true .le (ll x) (nu 10)
    · identityF true .le (nu 10) (ll x)
  · identityF true .eq (ll x) (nu 10)

def closure := Form.all (imp (M x) (M (next x)))

local macro "doubleWitness " u:term:max up:term:max : tactic =>
  `(tactic| (
    openF (Form.conj (nz x) (leF $u (.log x))).neg
    witnessF (M (next $u)) with (twice x)
    splitF (Form.conj (nz (twice x)) (leF (next $u) (.log (twice x))))
    · witnessF Base.nzDbl.sentence.neg with x
      splitF (Form.conj (nz x) (nz (twice x)).neg)
      · identityF false .eq x .zero
      · identityF false .eq (twice x) .zero
    · witnessF Base.doub.sentence.neg with $u
      witnessF (Form.ex (imp (.conj (nz x) (leF $up (.log x))) (leF (next $up) (.log (twice x)))).neg) with x
      splitF (Form.conj (.conj (nz x) (leF $u (.log x))) (leF (next $u) (.log (twice x))).neg)
      · splitF (Form.conj (nz x) (leF $u (.log x)))
        · identityF false .eq x .zero
        · identityF true .le $u (.log x)
      · identityF true .le (next $u) (.log (twice x))))

def m_successor : FromFEAS c closure := by
  eigenF closure
  openF (imp (M x) (M (next x)))
  eigenF (M x).neg
  doubleWitness y z

namespace Teeth

private def cutMiddle {a b} (d : FromFEAS true a) (step : LK true (a.neg :: b :: FEAS.map Form.neg)) :
    FromFEAS true b := by
  refine .two (.cut rfl a) (.one (.weak ?_) d) step
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact .head _
  · exact .tail _ (.tail _ hf)

local macro "advance " n:num " using " d:term : tactic =>
  `(tactic| (
    apply cutMiddle (a := M (nu $n)) $d
    eigenF (M (nu $n)).neg
    doubleWitness (nu $n) (nu $n)))

/-- Each cut hides the preceding existential witness. Doubling happens on
    an eigenvariable, so the next witness only contains two variable leaves. -/
def cutFive : FromFEAS true (M (nu 5)) := by
  have d₁ : FromFEAS true (M (nu 1)) := by advance 0 using m_zero
  have d₂ : FromFEAS true (M (nu 2)) := by advance 1 using d₁
  have d₃ : FromFEAS true (M (nu 3)) := by advance 2 using d₂
  have d₄ : FromFEAS true (M (nu 4)) := by advance 3 using d₃
  advance 4 using d₄

theorem cut_size : maxLeafSize cutFive = 11 := by decide
theorem cut_breaks_bound : maxLeafSize cutFive < 2^5 := by rw [cut_size]; decide

end Teeth
end Feasnum.Sazonov
