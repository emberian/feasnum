import Init

namespace Feasnum.Mspt

inductive SortId where | K | N
deriving DecidableEq, Repr

structure Slot where
  sort : SortId
  grade : Option Nat -- none denotes the entire carrier (ordinary LPT)
deriving DecidableEq, Repr

abbrev K (w : Nat) : Slot := ⟨.K,some w⟩
abbrev full (s : SortId) : Slot := ⟨s,none⟩

inductive Ix : List Slot → Slot → Type where
  | here : Ix (b::Γ) b
  | there : Ix Γ b → Ix (a::Γ) b

inductive Term (Γ : List Slot) : SortId → Type where
  | var {b} (i : Ix Γ b) : Term Γ b.sort
  | num (n : Nat) : Term Γ s
  | succ (x : Term Γ s) : Term Γ s
  | add (x y : Term Γ s) : Term Γ s
  | mul (x y : Term Γ s) : Term Γ s
  | expKN (x : Term Γ .K) : Term Γ .N
  | expN (x : Term Γ .N) : Term Γ .N
  | iota (x : Term Γ .K) : Term Γ .N

abbrev Env (Γ : List Slot) := ∀ {b}, Ix Γ b → Option Nat
abbrev Sub (Γ Δ : List Slot) := ∀ {b}, Ix Γ b → Term Δ b.sort
abbrev Ren (Γ Δ : List Slot) := ∀ {b}, Ix Γ b → Ix Δ b

def extend (ρ : Env Γ) (v : Option Nat) : Env (b::Γ)
  | _, .here => v | _, .there i => ρ i

def Term.sub (σ : Sub Γ Δ) : Term Γ s → Term Δ s
  | .var i => σ i | .num n => .num n
  | .succ a => .succ (a.sub σ) | .add a b => .add (a.sub σ) (b.sub σ)
  | .mul a b => .mul (a.sub σ) (b.sub σ)
  | .expN a => .expN (a.sub σ) | .expKN a => .expKN (a.sub σ) | .iota a => .iota (a.sub σ)

def Term.ren (σ : Ren Γ Δ) (t : Term Γ s) := t.sub (fun i => .var (σ i))

def liftSub (σ : Sub Γ Δ) : Sub (b::Γ) (b::Δ)
  | _, .here => .var .here | _, .there i => (σ i).ren Ix.there

def single (t : Term Γ b.sort) : Sub (b::Γ) Γ
  | _, .here => t | _, .there i => .var i

inductive Form : List Slot → Type where
  | bot : Form Γ
  | defined (t : Term Γ s) : Form Γ
  | eq (a b : Term Γ s) : Form Γ
  | imp (a b : Form Γ) : Form Γ
  | conj (a b : Form Γ) : Form Γ
  | all (b : Slot) (a : Form (b::Γ)) : Form Γ
  | ex (b : Slot) (a : Form (b::Γ)) : Form Γ

def Form.sub (σ : Sub Γ Δ) : Form Γ → Form Δ
  | .bot => .bot | .defined t => .defined (t.sub σ) | .eq s t => .eq (s.sub σ) (t.sub σ)
  | .imp a b => .imp (a.sub σ) (b.sub σ) | .conj a b => .conj (a.sub σ) (b.sub σ)
  | .all b a => .all b (a.sub (liftSub σ)) | .ex b a => .ex b (a.sub (liftSub σ))

def wk (a : Form Γ) : Form (b::Γ) := a.sub (fun i => .var (.there i))

structure FiniteStageModel where
  K_cap : Nat
  N_cap : Nat

def FiniteStageModel.cap (M : FiniteStageModel) : SortId → Nat
  | .K => M.K_cap | .N => M.N_cap

def clip (c n : Nat) := if n ≤ c then some n else none
def evalTerm (M : FiniteStageModel) (ρ : Env Γ) {s} : Term Γ s → Option Nat
  | .var i => ρ i | .num n => clip (M.cap s) n
  | .succ t => (evalTerm M ρ t).bind (fun x => clip (M.cap s) (x+1))
  | .add a b => do let x ← evalTerm M ρ a; let y ← evalTerm M ρ b; clip (M.cap s) (x+y)
  | .mul a b => do let x ← evalTerm M ρ a; let y ← evalTerm M ρ b; clip (M.cap s) (x*y)
  | .expKN t => (evalTerm M ρ t).bind (fun x => clip M.N_cap (2^x))
  | .expN t => (evalTerm M ρ t).bind (fun x => clip M.N_cap (2^x))
  | .iota t => (evalTerm M ρ t).bind (clip M.N_cap)

def InRange (M : FiniteStageModel) (m : Nat) (b : Slot) (n : Nat) :=
  n ≤ M.cap b.sort ∧ match b.grade with | none => True | some w => n ≤ m+w

def Good (M : FiniteStageModel) (m : Nat) (ρ : Env Γ) :=
  ∀ {b} (i : Ix Γ b), ∃ v, ρ i = some v ∧ InRange M m b v

def Holds (M : FiniteStageModel) (m : Nat) (ρ : Env Γ) : Form Γ → Prop
  | .bot => False | .defined t => ∃ v, evalTerm M ρ t = some v
  | .eq t u => ∃ v, evalTerm M ρ t = some v ∧ evalTerm M ρ u = some v
  | .imp a b => Holds M m ρ a → Holds M m ρ b
  | .conj a b => Holds M m ρ a ∧ Holds M m ρ b
  | .all b a => ∀ v, InRange M m b v → Holds M m (extend ρ (some v)) a
  | .ex b a => ∃ v, InRange M m b v ∧ Holds M m (extend ρ (some v)) a

private theorem eval_sub (t : Term Γ s) (σ : Sub Γ Δ) (ρ : Env Δ) :
    evalTerm M ρ (t.sub σ) = evalTerm M (fun i => evalTerm M ρ (σ i)) t := by
  induction t <;> simp [Term.sub,evalTerm, *]

private theorem eval_ren (t : Term Γ s) (σ : Ren Γ Δ) (ρ : Env Δ) :
    evalTerm M ρ (t.ren σ) = evalTerm M (fun i => ρ (σ i)) t :=
  eval_sub t (fun i => .var (σ i)) ρ

private theorem lifted (σ : Sub Γ Δ) (ρ : Env Δ) (v) :
    (fun {b'} (i : Ix (b::Γ) b') => evalTerm M (extend ρ v) (liftSub σ i)) =
    @extend Γ b (fun i => evalTerm M ρ (σ i)) v := by
  funext c i
  cases i <;> simp [liftSub,extend,evalTerm,eval_ren]

private theorem holds_sub (a : Form Γ) (σ : Sub Γ Δ) (ρ : Env Δ) :
    Holds M m ρ (a.sub σ) ↔ Holds M m (fun i => evalTerm M ρ (σ i)) a := by
  induction a generalizing Δ <;> simp [Form.sub,Holds,eval_sub, *,lifted]

private theorem holds_single {b : Slot} (a : Form (b::Γ)) (t : Term Γ b.sort) (ρ : Env Γ) :
    Holds M m ρ (a.sub (single t)) ↔ Holds M m (extend ρ (evalTerm M ρ t)) a := by
  rw [holds_sub]
  have eq : (fun {c} (i : Ix (b::Γ) c) => evalTerm M ρ (single t i)) =
      @extend Γ b ρ (evalTerm M ρ t) := by funext c i; cases i <;> rfl
  rw [eq]

private theorem holds_wk (a : Form Γ) (ρ : Env Γ) (v) :
    Holds M m (extend (b := b) ρ v) (wk a) ↔ Holds M m ρ a := by
  exact holds_sub a (fun i => .var (.there i)) _

private theorem good_extend (h : Good M m ρ) (v' : InRange M m b v) :
    Good M m (extend ρ (some v) : Env (b::_)) := by
  intro c i
  cases i with
  | here => exact ⟨_,rfl,v'⟩
  | there i => exact h i

private theorem clip_bound (h : clip c x = some v) : v ≤ c := by
  unfold clip at h; split at h <;> simp_all

private theorem bind_bound {v c : Nat} {f : Nat → Option Nat} {a : Option Nat} (h : (a.bind f) = some v)
    (hf : ∀ x, f x = some v → v ≤ c) : v ≤ c := by
  cases a <;> simp_all <;> exact hf _ h

private theorem eval_bound (t : Term Γ s) (g : Good M m ρ) (h : evalTerm M ρ t = some v) :
    v ≤ M.cap s := by
  cases t with
  | var i => obtain ⟨_,e,r,_⟩ := g i; change ρ i = some v at h; rw [h] at e; cases e; exact r
  | num => exact clip_bound h
  | add | mul => exact bind_bound h (fun _ hx => bind_bound hx (fun _ => clip_bound))
  | _ => exact bind_bound h (fun _ => clip_bound)

/-- Syntactic range certificate for the substitution arrow. A full-carrier
    binder still needs a separate LPT definedness proof. -/
inductive Arrow (m : Nat) : (b : Slot) → Term Γ b.sort → Type where
  | full (t : Term Γ s) : Arrow m (full s) t
  | var {s w w'} (i : Ix Γ ⟨s,some w⟩) (h : w ≤ w') :
      Arrow m ⟨s,some w'⟩ (@Term.var Γ ⟨s,some w⟩ i)
  | num {s w n} (h : n ≤ m+w) : Arrow m ⟨s,some w⟩ (.num n)
  | succ (p : Arrow m ⟨s,some w⟩ t) : Arrow m ⟨s,some (w+1)⟩ (.succ t)

private theorem arrow_range (p : Arrow m b t) (g : Good M m ρ) (h : evalTerm M ρ t = some v) :
    InRange M m b v := by
  constructor
  · exact eval_bound t g h
  · induction p generalizing v with
    | full => trivial
    | var i le =>
      obtain ⟨u,e,_,r⟩ := g i
      change ρ i = some v at h
      rw [e] at h; cases h
      dsimp at r ⊢; omega
    | num hn =>
      simp only [evalTerm,clip] at h
      split at h <;> simp_all
    | succ p ih =>
      simp only [evalTerm,Option.bind_eq_some_iff] at h
      obtain ⟨u,hu,hc⟩ := h
      have := ih g hu
      dsimp at this ⊢
      unfold clip at hc
      split at hc <;> simp_all <;> omega

/-- Along the dependency path the total number of successor edges is bounded
    by the difference of endpoint weights (also after path composition). -/
inductive Path : Nat → Nat → Nat → Prop where
  | edge (h : i+d ≤ j) : Path i d j
  | comp : Path i d j → Path j e k → Path i (d+e) k

theorem wdc (p : Path i d i) : d = 0 := by
  have aux {i d j} (p : Path i d j) : i+d ≤ j := by induction p <;> omega
  have := aux p; omega

theorem arrow_path (i : Ix Γ ⟨s,some w⟩) (h : w ≤ u) :
    Nonempty (Arrow m ⟨s,some (u+1)⟩ (.succ (@Term.var Γ ⟨s,some w⟩ i))) ∧ Path w 1 (u+1) :=
  ⟨⟨.succ (.var i h)⟩,.edge (by omega)⟩

abbrev Theory := {Γ : List Slot} → Form Γ → Prop

inductive D (T : Theory) (m : Nat) : {Γ : List Slot} → List (Form Γ) → Form Γ → Type where
  | hyp (h : a ∈ H) : D T m H a
  | law (h : T a) : D T m H a
  | impI : D T m (a::H) b → D T m H (.imp a b)
  | impE : D T m H (.imp a b) → D T m H a → D T m H b
  | conjI : D T m H a → D T m H b → D T m H (.conj a b)
  | left : D T m H (.conj a b) → D T m H a
  | right : D T m H (.conj a b) → D T m H b
  | absurd : D T m H .bot → D T m H a
  | refl : D T m H (.defined t) → D T m H (.eq t t)
  | strictL : D T m H (.eq t u) → D T m H (.defined t)
  | strictR : D T m H (.eq t u) → D T m H (.defined u)
  | substEq {a : Form (b::Γ)} : D T m H (.eq t u) → D T m H (a.sub (single t)) → D T m H (a.sub (single u))
  | succStrict : D T m H (.defined (.succ t)) → D T m H (.defined t)
  | addStrict : D T m H (.defined (.add t u)) → D T m H (.conj (.defined t) (.defined u))
  | varE (i : Ix Γ b) : D T m H (.defined (.var i))
  | allI {a : Form (b::Γ)} : D T m (H.map wk) a → D T m H (.all b a)
  | allE {a : Form (b::Γ)} (edge : Arrow m b t) : D T m H (.all b a) → D T m H (.defined t) → D T m H (a.sub (single t))
  | exI {a : Form (b::Γ)} (edge : Arrow m b t) : D T m H (a.sub (single t)) → D T m H (.defined t) → D T m H (.ex b a)
  | exE {a : Form (b::Γ)} : D T m H (.ex b a) → D T m (a :: H.map wk) (wk c) → D T m H c

/-- Every guarded substitution contributes a separate occurrence. Contexts and
    bound variable indices are retained even when two witnesses are identical. -/
structure Recorded (m : Nat) where
  context : List Slot
  binder : Slot
  witness : Term context binder.sort
  certificate : Arrow m binder witness

private def record (p : Arrow m b t) : Recorded m := ⟨_,b,t,p⟩

def D.arrows : D T m H a → List (Recorded m)
  | .hyp _ => []
  | .law _ => []
  | .varE _ => []
  | .impI d => d.arrows
  | .impE d e => d.arrows ++ e.arrows
  | .conjI d e => d.arrows ++ e.arrows
  | .left d => d.arrows
  | .right d => d.arrows
  | .absurd d => d.arrows
  | .refl d => d.arrows
  | .strictL d => d.arrows
  | .strictR d => d.arrows
  | .substEq d e => d.arrows ++ e.arrows
  | .succStrict d => d.arrows
  | .addStrict d => d.arrows
  | .allI d => d.arrows
  | .allE p d e => record p :: (d.arrows ++ e.arrows)
  | .exI p d e => record p :: (d.arrows ++ e.arrows)
  | .exE d e => d.arrows ++ e.arrows

/-- Variable source and successive unit-growth edges of a graded certificate.
    Constant arrows have no variable source. Full-carrier LPT has no weight. -/
def Term.source : Term Γ s → Option (Nat × Nat)
  | @Term.var _ b _ => b.grade.map (fun w => (w,0))
  | .succ t => t.source.map (fun (w,d) => (w,d+1))
  | _ => none

def Arrow.source {b : Slot} {t : Term Γ b.sort} (_ : Arrow m b t) :=
  if b.grade.isSome then t.source else none

theorem arrow_weight (p : Arrow m b t) (h : p.source = some (i,d)) :
    ∃ w, b.grade = some w ∧ i+d ≤ w := by
  induction p generalizing i d with
  | full | num => contradiction
  | var _ le => cases h; exact ⟨_,rfl,by omega⟩
  | succ p ih =>
    simp only [Arrow.source,Option.isSome_some,ite_true,Term.source,
      Option.map_eq_some_iff] at h
    obtain ⟨⟨j,e⟩,src,eq⟩ := h
    cases eq
    obtain ⟨w,hw,le⟩ := ih (i := j) (d := e) src
    cases hw
    exact ⟨_,rfl,by omega⟩

theorem recorded_edge (e : Recorded m) (src : e.certificate.source = some (i,d))
    (dst : e.binder.grade = some w) : Path i d w := by
  obtain ⟨j,h,le⟩ := arrow_weight e.certificate src
  rw [dst] at h; cases h
  exact .edge le

/-- Transitive closure of the recorded graded dependencies. Composing by
    grade overapproximates composition at an identified variable slot. -/
inductive Dependencies (edges : List (Recorded m)) : Nat → Nat → Nat → Prop where
  | arrow (e : Recorded m) (used : e ∈ edges)
      (src : e.certificate.source = some (i,d)) (dst : e.binder.grade = some j) :
      Dependencies edges i d j
  | comp : Dependencies edges i d j → Dependencies edges j e k → Dependencies edges i (d+e) k

theorem derivation_wdc (d : D T m H a) (cycle : Dependencies d.arrows w growth w) : growth = 0 := by
  have path {i n j} (p : Dependencies d.arrows i n j) : Path i n j := by
    induction p with
    | arrow e _ src dst => exact recorded_edge e src dst
    | comp _ _ ih jh => exact .comp ih jh
  exact wdc (path cycle)

def Form.weight : Form Γ → Nat
  | .bot | .defined _ | .eq _ _ => 0
  | .conj a b | .imp a b => max a.weight b.weight
  | .all b a | .ex b a => max (b.grade.getD 0) a.weight

/-- Largest binder grade displayed in the proof's conclusions. -/
def D.maxWeight {a : Form Γ} : D T m H a → Nat
  | .hyp _ => a.weight
  | .law _ => a.weight
  | .varE _ => a.weight
  | .impI d => max a.weight d.maxWeight
  | .impE d e => max a.weight (max d.maxWeight e.maxWeight)
  | .conjI d e => max a.weight (max d.maxWeight e.maxWeight)
  | .left d => max a.weight d.maxWeight
  | .right d => max a.weight d.maxWeight
  | .absurd d => max a.weight d.maxWeight
  | .refl d => max a.weight d.maxWeight
  | .strictL d => max a.weight d.maxWeight
  | .strictR d => max a.weight d.maxWeight
  | .substEq d e => max a.weight (max d.maxWeight e.maxWeight)
  | .succStrict d => max a.weight d.maxWeight
  | .addStrict d => max a.weight d.maxWeight
  | .allI d => max a.weight d.maxWeight
  | .allE _ d e => max a.weight (max d.maxWeight e.maxWeight)
  | .exI _ d e => max a.weight (max d.maxWeight e.maxWeight)
  | .exE d e => max a.weight (max d.maxWeight e.maxWeight)

private theorem restrict_laws {a : Form Γ} (d : D T m H a) (fit : d.maxWeight ≤ W)
    (changeLaw : ∀ {Δ} (f : Form Δ), f.weight ≤ W → T f → U f) : Nonempty (D U m H a) := by
  induction d <;> simp only [D.maxWeight,Nat.max_le] at fit
  case hyp h => exact ⟨.hyp h⟩
  case law h => exact ⟨.law (changeLaw _ fit h)⟩
  case varE i => exact ⟨.varE i⟩
  case impI d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.impI p⟩
  case impE d e ih1 ih2 =>
    obtain ⟨p⟩ := ih1 fit.2.1
    obtain ⟨q⟩ := ih2 fit.2.2
    exact ⟨.impE p q⟩
  case conjI d e ih1 ih2 =>
    obtain ⟨p⟩ := ih1 fit.2.1
    obtain ⟨q⟩ := ih2 fit.2.2
    exact ⟨.conjI p q⟩
  case left d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.left p⟩
  case right d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.right p⟩
  case absurd d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.absurd p⟩
  case refl d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.refl p⟩
  case strictL d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.strictL p⟩
  case strictR d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.strictR p⟩
  case substEq d e ih1 ih2 =>
    obtain ⟨p⟩ := ih1 fit.2.1
    obtain ⟨q⟩ := ih2 fit.2.2
    exact ⟨.substEq p q⟩
  case succStrict d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.succStrict p⟩
  case addStrict d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.addStrict p⟩
  case allI d ih1 =>
    obtain ⟨p⟩ := ih1 fit.2
    exact ⟨.allI p⟩
  case allE p d e ih1 ih2 =>
    obtain ⟨d⟩ := ih1 fit.2.1
    obtain ⟨e⟩ := ih2 fit.2.2
    exact ⟨.allE p d e⟩
  case exI p d e ih1 ih2 =>
    obtain ⟨d⟩ := ih1 fit.2.1
    obtain ⟨e⟩ := ih2 fit.2.2
    exact ⟨.exI p d e⟩
  case exE d e ih1 ih2 =>
    obtain ⟨p⟩ := ih1 fit.2.1
    obtain ⟨q⟩ := ih2 fit.2.2
    exact ⟨.exE p q⟩

def ValidTheory (T : Theory) (M : FiniteStageModel) (m : Nat) :=
  ∀ {Γ} {a : Form Γ}, T a → ∀ (ρ : Env Γ), Good M m ρ → Holds M m ρ a

private theorem wk_hyps {H : List (Form Γ)} (h : ∀ a ∈ H, Holds M m ρ a) :
    ∀ f ∈ H.map (wk (b := b)), Holds M m (extend ρ v) f := by
  rintro _ hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact (holds_wk ..).mpr (h a ha)

theorem lpt_sound {a : Form Γ} (d : D T m H a) (model : ValidTheory T M m) (ρ : Env Γ)
    (g : Good M m ρ) (hyps : ∀ f ∈ H, Holds M m ρ f) : Holds M m ρ a := by
  induction d with
  | hyp h => exact hyps _ h
  | law h => exact model h ρ g
  | impI _ ih => intro ha; exact ih ρ g (by intro f hf; rcases List.mem_cons.mp hf with rfl|hf; exact ha; exact hyps _ hf)
  | impE _ _ ih jh => exact ih ρ g hyps (jh ρ g hyps)
  | conjI _ _ ih jh => exact ⟨ih ρ g hyps,jh ρ g hyps⟩
  | left _ ih => exact (ih ρ g hyps).1
  | right _ ih => exact (ih ρ g hyps).2
  | absurd _ ih => exact False.elim (ih ρ g hyps)
  | refl _ ih => obtain ⟨v,h⟩ := ih ρ g hyps; exact ⟨v,h,h⟩
  | strictL _ ih => obtain ⟨v,h,_⟩ := ih ρ g hyps; exact ⟨v,h⟩
  | strictR _ ih => obtain ⟨v,_,h⟩ := ih ρ g hyps; exact ⟨v,h⟩
  | substEq _ _ ih jh =>
    obtain ⟨v,ht,hu⟩ := ih ρ g hyps
    apply (holds_single ..).mpr
    rw [hu,← ht]
    exact (holds_single ..).mp (jh ρ g hyps)
  | succStrict _ ih =>
    obtain ⟨v,h⟩ := ih ρ g hyps
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,hx⟩
  | addStrict _ ih =>
    obtain ⟨v,h⟩ := ih ρ g hyps
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨⟨x,hx⟩,y,hy⟩
  | varE i => obtain ⟨v,h,_⟩ := g i; exact ⟨v,h⟩
  | allI _ ih => intro v hv; exact ih _ (good_extend g hv) (wk_hyps hyps)
  | allE edge _ _ ih jh =>
    obtain ⟨v,h⟩ := jh ρ g hyps
    apply (holds_single ..).mpr
    rw [h]
    exact ih ρ g hyps v (arrow_range edge g h)
  | exI edge _ _ ih jh =>
    obtain ⟨v,h⟩ := jh ρ g hyps
    exact ⟨v,arrow_range edge g h, h ▸ (holds_single ..).mp (ih ρ g hyps)⟩
  | exE _ _ ih jh =>
    obtain ⟨v,hv,ha⟩ := ih ρ g hyps
    apply (holds_wk _ _ (some v)).mp
    apply jh _ (good_extend g hv)
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact wk_hyps hyps _ hf


abbrev theta : Nat := 2^1024
def zeroK : Form Γ := .defined (.num (s := .K) 0)

def successor (w : Nat) : Form Γ := .all (K w) (.ex (K (w+1))
  (.eq (.var .here) (.succ (@Term.var _ (K w) (.there .here)))))

def landing : Form Γ := .all (full .K) (.ex (full .N)
  (.eq (.var .here) (.expKN (.var (.there .here)))))

def exclusion : Form Γ := .imp (.ex (full .K) (.eq (.iota (.var .here)) (.num theta))) .bot

inductive T1 (W : Nat) : {Γ : List Slot} → Form Γ → Prop where
  | zero : T1 W zeroK
  | step (h : w+1 ≤ W) : T1 W (successor w)
  | exp : T1 W landing
  | short : T1 W exclusion

set_option exponentiation.threshold 1030 in
theorem t1_model (fit : m+W ≤ M.K_cap) (short : M.K_cap < theta) (long : theta ≤ M.N_cap)
    (expFit : 2^M.K_cap ≤ M.N_cap) : ValidTheory (T1 W) M m := by
  intro Γ a law ρ _
  cases law with
  | zero => exact ⟨0,by simp [evalTerm,clip]⟩
  | @step w hw =>
    intro v hv
    have v' : v ≤ m+w := hv.2
    have cap : v+1 ≤ M.K_cap := by omega
    exact ⟨v+1,⟨cap,by dsimp; omega⟩,v+1,rfl,by simp [evalTerm,extend,FiniteStageModel.cap,clip,cap]⟩
  | exp =>
    intro v hv
    have bound := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hv.1) expFit
    exact ⟨2^v,⟨bound,trivial⟩,2^v,rfl,by simp [evalTerm,extend,clip,bound]⟩
  | short =>
    rintro ⟨v,hv,u,h,h'⟩
    have vk : v ≤ M.K_cap := hv.1
    have vn : v ≤ M.N_cap := by omega
    simp [evalTerm,extend,clip,vn,FiniteStageModel.cap,long] at h h'
    omega

theorem mspt_graded_sound {a : Form Γ} (d : D (T1 W) m H a) (fit : m+W ≤ M.K_cap)
    (short : M.K_cap < theta) (long : theta ≤ M.N_cap) (expFit : 2^M.K_cap ≤ M.N_cap)
    (ρ : Env Γ) (g : Good M m ρ) (hyps : ∀ f ∈ H, Holds M m ρ f) : Holds M m ρ a :=
  lpt_sound d (t1_model fit short long expFit) ρ g hyps

def concrete : FiniteStageModel := ⟨64,theta⟩
def emptyEnv : Env [] := fun i => nomatch i

set_option exponentiation.threshold 1030 in
theorem t1_analogue_consistent (fit : m+W ≤ 64) :
    ¬ Nonempty (D (T1 W) m ([] : List (Form [])) .bot) := by
  rintro ⟨d⟩
  exact mspt_graded_sound (M := concrete) d fit
    (Nat.lt_of_lt_of_le (by decide : 64 < 2^7) (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 1024)))
    (Nat.le_refl theta)
    (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 1024)) emptyEnv
    (fun i => nomatch i) (by simp)

theorem t1_consistent_at_proof_weight (d : D (T1 V) m ([] : List (Form [])) .bot)
    (fit : m+d.maxWeight ≤ 64) : False := by
  apply t1_analogue_consistent fit
  apply restrict_laws d (Nat.le_refl _)
  intro Δ f le law
  cases law with
  | zero => exact .zero
  | exp => exact .exp
  | short => exact .short
  | step _ =>
    apply T1.step
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) le

/-- Eliminate the existential in graded successor closure, using strictness
    of its equation to recover a defined successor. -/
def succDefined {t : Term [] .K} (edge : Arrow m (K w) t) (fit : w+1 ≤ W)
    (d : D (T1 W) m [] (.defined t)) : D (T1 W) m [] (.defined (.succ t)) := by
  let step := D.allE edge (D.law (T1.step fit)) d
  apply D.exE step
  exact .strictR (.hyp (.head _))

def twice_successor : D (T1 2) 0 ([] : List (Form []))
    (.ex (K 2) (.eq (.var .here) (.succ (.succ (.num 0))))) := by
  let z : Term [] .K := .num 0
  let e : Arrow 0 (K 0) z := .num (by decide)
  let dz : D (T1 2) 0 [] (.defined z) := .law T1.zero
  let two := succDefined (.succ e) (by decide : 1+1 ≤ 2)
    (succDefined e (by decide : 0+1 ≤ 2) dz)
  exact .exI (.succ (.succ e)) (.refl two) two

/-- Closed atomic formulas of the instantiated fragment. -/
inductive GroundAtom where
  | defined (t : Term [] s)
  | eq (t u : Term [] s)

def GroundAtom.form : GroundAtom → Form []
  | .defined t => .defined t | .eq t u => .eq t u

def GroundAtom.check (M : FiniteStageModel) : GroundAtom → Bool
  | .defined t => (evalTerm M emptyEnv t).isSome
  | .eq t u => match evalTerm M emptyEnv t, evalTerm M emptyEnv u with
    | some a, some b => a == b | _, _ => false

private theorem atom_correct (q : GroundAtom) : q.check M = true ↔ Holds M m emptyEnv q.form := by
  cases q with
  | defined t => cases e : evalTerm M emptyEnv t <;> simp [GroundAtom.check,GroundAtom.form,Holds,e]
  | eq t u =>
    cases e : evalTerm M emptyEnv t <;> cases f : evalTerm M emptyEnv u <;>
      simp [GroundAtom.check,GroundAtom.form,Holds,e,f] <;> exact eq_comm

/-- Only atomic reductions are initial sequents of the finite diagram. -/
inductive Diagram (M : FiniteStageModel) : {Γ : List Slot} → Form Γ → Prop where
  | entry (q : GroundAtom) : Diagram M (if q.check M then q.form else .imp q.form .bot)

theorem diagram_valid (M : FiniteStageModel) (m) : ValidTheory (Diagram M) M m := by
  intro Γ a law
  cases law with
  | entry q =>
    intro ρ _
    have e : @ρ = @emptyEnv := by funext b i; exact nomatch i
    subst ρ
    split <;> rename_i test
    · exact (atom_correct q).mp test
    · exact fun h => test ((atom_correct q).mpr h)

inductive Ground : Form [] → Type where
  | atom (q : GroundAtom) : Ground q.form
  | bot : Ground .bot
  | conj : Ground a → Ground b → Ground (.conj a b)
  | imp : Ground a → Ground b → Ground (.imp a b)

private abbrev Proves (M : FiniteStageModel) (m : Nat) (a : Form []) :=
  (H : List (Form [])) → D (Diagram M) m H a

/-- Truth-table proof search returns an actual ND derivation on either branch. -/
def Ground.solve (M : FiniteStageModel) (m : Nat) (q : Ground a) :
    Proves M m a ⊕ Proves M m (.imp a .bot) := by
  cases q with
  | atom q =>
    by_cases h : q.check M = true
    · exact .inl (fun _ => .law (by simpa [h] using Diagram.entry (M := M) q))
    · exact .inr (fun _ => .law (by simpa [h] using Diagram.entry (M := M) q))
  | bot => exact .inr (fun _ => .impI (.hyp (.head _)))
  | conj left right =>
    cases left.solve M m with
    | inr na => exact .inr (fun _ => .impI (.impE (na _) (.left (.hyp (.head _)))))
    | inl pa =>
      cases right.solve M m with
      | inr nb => exact .inr (fun _ => .impI (.impE (nb _) (.right (.hyp (.head _)))))
      | inl pb => exact .inl (fun _ => .conjI (pa _) (pb _))
  | imp left right =>
    cases right.solve M m with
    | inl pb => exact .inl (fun _ => .impI (pb _))
    | inr nb =>
      cases left.solve M m with
      | inr na => exact .inl (fun _ => .impI (.absurd (.impE (na _) (.hyp (.head _)))))
      | inl pa => exact .inr (fun _ => .impI (.impE (nb _) (.impE (.hyp (.head _)) (pa _))))

termination_by structural q

private theorem diagram_sound (d : D (Diagram M) m H a) (hyps : ∀ f ∈ H, Holds M m emptyEnv f) :
    Holds M m emptyEnv a := lpt_sound d (diagram_valid M m) emptyEnv (fun i => nomatch i) hyps

theorem lpt_completeness (q : Ground a) (hs : ∀ f ∈ H, Nonempty (Ground f)) :
    Nonempty (D (Diagram M) m H a) ↔ ((∀ f ∈ H, Holds M m emptyEnv f) → Holds M m emptyEnv a) := by
  constructor
  · rintro ⟨d⟩; exact diagram_sound d
  · intro entails
    cases q.solve M m with
    | inl d => exact ⟨d H⟩
    | inr na =>
      classical
      apply Classical.byContradiction
      intro fail
      have affirm : ∀ f ∈ H, Holds M m emptyEnv f := by
        intro f hf
        obtain ⟨p⟩ := hs f hf
        cases p.solve M m with
        | inl yes => exact diagram_sound (yes []) (by simp)
        | inr no => exact False.elim (fail ⟨.absurd (.impE (no H) (.hyp hf))⟩)
      exact diagram_sound (na H) affirm (entails affirm)

/-- Split over a finite list of possible stage tables. Every successful
    branch carries a proof in the same guarded calculus used for soundness. -/
inductive Cases (m : Nat) (H : List (Form [])) (a : Form []) : List FiniteStageModel → Type where
  | nil : Cases m H a []
  | cons : D (Diagram M) m H a → Cases m H a Ms → Cases m H a (M::Ms)

theorem bounded_countermodel (q : Ground a) (hs : ∀ f ∈ H, Nonempty (Ground f))
    (fail : ¬ Nonempty (Cases m H a stages)) :
    ∃ M ∈ stages, (∀ f ∈ H, Holds M m emptyEnv f) ∧ ¬ Holds M m emptyEnv a := by
  classical
  induction stages with
  | nil => exact False.elim (fail ⟨.nil⟩)
  | cons M Ms ih =>
    by_cases h : Nonempty (D (Diagram M) m H a)
    · obtain ⟨d⟩ := h
      obtain ⟨N,hn,rest⟩ := ih (fun ⟨e⟩ => fail ⟨.cons d e⟩)
      exact ⟨N,.tail _ hn,rest⟩
    · rw [lpt_completeness q hs] at h
      exact ⟨M,.head _,Classical.not_imp.mp h⟩

namespace Teeth

inductive Unguarded (m : Nat) {Γ} (H : List (Form Γ)) : Form Γ → Type where
  | allE (edge : Arrow m b t) (d : D (fun _ => False) m H (.all b a)) :
      Unguarded m H (Form.sub (single t) a)

def allDefined : Form [] := .all (full .K) (.defined (.var .here))
def overflow : Term [] .K := .succ (.num 10)
def badAllE : Unguarded 0 [] (.defined overflow) :=
  .allE (b := full .K) (.full overflow) (a := .defined (.var .here)) (.allI (.varE .here))

theorem unguarded_allE_fails :
    Nonempty (Unguarded 0 [] (.defined overflow)) ∧
    ¬ Holds ⟨10,16⟩ 0 emptyEnv (.defined overflow) := by
  exact ⟨⟨badAllE⟩,by simp [Holds,overflow,evalTerm,FiniteStageModel.cap,clip]⟩

/-- The graph formulation of total K exponentiation uses the existing
    cross-series exponential and the inclusion. Both terms are well sorted. -/
def expKStep (w : Nat) : Form Γ := .all (K w) (.ex (K (w+1))
  (.eq (.iota (.var .here)) (.expKN (.var (.there .here)))))

def plantedExp : D (fun a => a = expKStep 0) 4 ([] : List (Form [])) (expKStep 0) := .law rfl

theorem expK_plus_one_fails : ¬ Holds ⟨10,16⟩ 4 emptyEnv (expKStep 0) := by
  intro h
  obtain ⟨y,hy,v,h₁,h₂⟩ := h 4 ⟨by decide,by decide⟩
  have hy' : y ≤ 10 := hy.1
  have yn : y ≤ 16 := by omega
  simp [evalTerm,extend,clip,yn] at h₁ h₂
  omega

end Teeth
end Feasnum.Mspt
