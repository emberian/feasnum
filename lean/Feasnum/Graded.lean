import Init

/-!
# The graded many-sorted calculus of partial terms

Two series, `K` (short) and `N` (long). A bound variable carries a slot: a
sort and, optionally, a grade `w`. The only way to instantiate a quantifier
at a term `t` is to supply a derivation of the atomic formula `t ∈ b`
("`t` denotes an event inside the range of the binder `b`"). There is no
separate syntactic side condition on `t`, and no base parameter in the
calculus: everything a proof knows about ranges it has derived.

A stage interprets each series as an initial segment of the natural numbers
(possibly all of them) and each grade as an initial segment of its series,
growing with the grade.
-/

namespace Feasnum.Graded

inductive SortId where | K | N
deriving DecidableEq, Repr

structure Slot where
  sort : SortId
  grade : Option Nat -- `none`: the whole series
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

abbrev Env (Γ : List Slot) := (b : Slot) → Ix Γ b → Option Nat
abbrev Sub (Γ Δ : List Slot) := (b : Slot) → Ix Γ b → Term Δ b.sort

def extend (ρ : Env Γ) (v : Option Nat) : Env (b::Γ)
  | _, .here => v | _, .there i => ρ _ i

def Term.sub (σ : Sub Γ Δ) : Term Γ s → Term Δ s
  | .var i => σ _ i | .num n => .num n
  | .succ a => .succ (a.sub σ) | .add a b => .add (a.sub σ) (b.sub σ)
  | .mul a b => .mul (a.sub σ) (b.sub σ)
  | .expN a => .expN (a.sub σ) | .expKN a => .expKN (a.sub σ) | .iota a => .iota (a.sub σ)

def shift : Sub Γ (b::Γ) := fun _ i => .var (.there i)
def idSub : Sub Γ Γ := fun _ i => .var i
def comp (σ : Sub Γ Δ) (τ : Sub Δ Θ) : Sub Γ Θ := fun _ i => (σ _ i).sub τ

def liftSub (σ : Sub Γ Δ) : Sub (b::Γ) (b::Δ)
  | _, .here => .var .here | _, .there i => (σ _ i).sub shift

def cons (t : Term Δ b.sort) (σ : Sub Γ Δ) : Sub (b::Γ) Δ
  | _, .here => t | _, .there i => σ _ i

def single (t : Term Γ b.sort) : Sub (b::Γ) Γ := cons t idSub

inductive Form : List Slot → Type where
  | bot : Form Γ
  /-- `t` denotes an event of its series that lies in the range of the slot `b`. -/
  | mem (b : Slot) (t : Term Γ b.sort) : Form Γ
  | eq (a b : Term Γ s) : Form Γ
  | imp (a b : Form Γ) : Form Γ
  | conj (a b : Form Γ) : Form Γ
  | all (b : Slot) (a : Form (b::Γ)) : Form Γ
  | ex (b : Slot) (a : Form (b::Γ)) : Form Γ

def Form.sub (σ : Sub Γ Δ) : Form Γ → Form Δ
  | .bot => .bot | .mem b t => .mem b (t.sub σ) | .eq s t => .eq (s.sub σ) (t.sub σ)
  | .imp a b => .imp (a.sub σ) (b.sub σ) | .conj a b => .conj (a.sub σ) (b.sub σ)
  | .all b a => .all b (a.sub (liftSub σ)) | .ex b a => .ex b (a.sub (liftSub σ))

def wk (a : Form Γ) : Form (b::Γ) := a.sub shift

/-! ## Substitution algebra -/

theorem Term.sub_sub (t : Term Γ s) (σ : Sub Γ Δ) (τ : Sub Δ Θ) :
    (t.sub σ).sub τ = t.sub (comp σ τ) := by
  induction t <;> simp [Term.sub,comp, *]

theorem Term.sub_id (t : Term Γ s) : t.sub idSub = t := by
  induction t <;> simp [Term.sub,idSub, *]

theorem lift_comp (σ : Sub Γ Δ) (τ : Sub Δ Θ) :
    comp (liftSub (b := b) σ) (liftSub τ) = liftSub (comp σ τ) := by
  funext c i
  cases i with
  | here => rfl
  | there i =>
    show ((σ c i).sub shift).sub (liftSub τ) = ((σ c i).sub τ).sub shift
    rw [Term.sub_sub,Term.sub_sub]; rfl

theorem lift_id : liftSub (b := b) (idSub : Sub Γ Γ) = idSub := by
  funext c i; cases i <;> rfl

theorem Form.sub_sub (a : Form Γ) : ∀ {Δ Θ} (σ : Sub Γ Δ) (τ : Sub Δ Θ),
    (a.sub σ).sub τ = a.sub (comp σ τ) := by
  induction a <;> intros <;> simp [Form.sub,Term.sub_sub,lift_comp, *]

theorem Form.sub_id (a : Form Γ) : a.sub idSub = a := by
  induction a <;> simp [Form.sub,Term.sub_id,lift_id, *]

theorem lift_cons {b : Slot} (σ : Sub Γ Δ) (t : Term Δ b.sort) : comp (liftSub σ) (single t) = cons t σ := by
  funext c i
  cases i with
  | here => rfl
  | there i =>
    show ((σ c i).sub shift).sub (single t) = σ c i
    rw [Term.sub_sub]; exact Term.sub_id _

theorem sub_lift_single (a : Form (b::Γ)) (σ : Sub Γ Δ) (t : Term Δ b.sort) :
    (a.sub (liftSub σ)).sub (single t) = a.sub (cons t σ) := by
  rw [Form.sub_sub,lift_cons]

theorem lift_shift_single (a : Form (b::Γ)) :
    (a.sub (liftSub shift)).sub (single (.var .here)) = a := by
  rw [sub_lift_single]
  have e : cons (.var .here) (shift (b := b)) = (idSub : Sub (b::Γ) (b::Γ)) := by
    funext c i; cases i <;> rfl
  rw [e,Form.sub_id]

/-! ## Stages -/

def Fits : Option Nat → Nat → Prop
  | none, _ => True
  | some c, n => n ≤ c

theorem Fits.down {c : Option Nat} (h : Fits c n) (le : k ≤ n) : Fits c k := by
  cases c with
  | none => trivial
  | some c => exact Nat.le_trans le h

/-- A stage: each series is an initial segment of ℕ (`none`: all of ℕ), and
    each grade of a series is an initial segment growing with the grade. -/
structure Stage where
  cap : SortId → Option Nat
  rng : SortId → Nat → Option Nat
  mono : ∀ s w w' n, w ≤ w' → Fits (rng s w) n → Fits (rng s w') n

def GradeFits (M : Stage) (s : SortId) : Option Nat → Nat → Prop
  | none, _ => True
  | some w, n => Fits (M.rng s w) n

def InRange (M : Stage) (b : Slot) (n : Nat) : Prop :=
  Fits (M.cap b.sort) n ∧ GradeFits M b.sort b.grade n

theorem Fits.zero (c : Option Nat) : Fits c 0 := by
  cases c with
  | none => trivial
  | some c => exact Nat.zero_le c

theorem zero_inRange (M : Stage) (b : Slot) : InRange M b 0 := by
  obtain ⟨s,g⟩ := b
  cases g with
  | none => exact ⟨Fits.zero _,trivial⟩
  | some w => exact ⟨Fits.zero _,Fits.zero _⟩

theorem InRange.down (h : InRange M b n) (le : k ≤ n) : InRange M b k := by
  obtain ⟨s,g⟩ := b
  cases g with
  | none => exact ⟨h.1.down le,trivial⟩
  | some w => exact ⟨h.1.down le,Fits.down (c := M.rng s w) h.2 le⟩

open Classical in
noncomputable def clip (c : Option Nat) (n : Nat) : Option Nat := if Fits c n then some n else none

theorem clip_some : clip c n = some v ↔ Fits c n ∧ n = v := by
  unfold clip; split <;> simp [*]

theorem clip_of_fits (h : Fits c n) : clip c n = some n := clip_some.mpr ⟨h,rfl⟩

noncomputable def evalTerm (M : Stage) (ρ : Env Γ) {s} : Term Γ s → Option Nat
  | .var i => ρ _ i | .num n => clip (M.cap s) n
  | .succ t => (evalTerm M ρ t).bind (fun x => clip (M.cap s) (x+1))
  | .add a b => (evalTerm M ρ a).bind (fun x => (evalTerm M ρ b).bind (fun y => clip (M.cap s) (x+y)))
  | .mul a b => (evalTerm M ρ a).bind (fun x => (evalTerm M ρ b).bind (fun y => clip (M.cap s) (x*y)))
  | .expKN t => (evalTerm M ρ t).bind (fun x => clip (M.cap .N) (2^x))
  | .expN t => (evalTerm M ρ t).bind (fun x => clip (M.cap .N) (2^x))
  | .iota t => (evalTerm M ρ t).bind (clip (M.cap .N))

def Good (M : Stage) (ρ : Env Γ) :=
  ∀ b (i : Ix Γ b), ∃ v, ρ b i = some v ∧ InRange M b v

def Holds (M : Stage) (ρ : Env Γ) : Form Γ → Prop
  | .bot => False
  | .mem b t => ∃ v, evalTerm M ρ t = some v ∧ InRange M b v
  | .eq t u => ∃ v, evalTerm M ρ t = some v ∧ evalTerm M ρ u = some v
  | .imp a b => Holds M ρ a → Holds M ρ b
  | .conj a b => Holds M ρ a ∧ Holds M ρ b
  | .all b a => ∀ v, InRange M b v → Holds M (extend ρ (some v)) a
  | .ex b a => ∃ v, InRange M b v ∧ Holds M (extend ρ (some v)) a

theorem eval_sub (t : Term Γ s) (σ : Sub Γ Δ) (ρ : Env Δ) :
    evalTerm M ρ (t.sub σ) = evalTerm M (fun b i => evalTerm M ρ (σ b i)) t := by
  induction t <;> simp [Term.sub,evalTerm, *]

theorem lifted (σ : Sub Γ Δ) (ρ : Env Δ) (v) :
    (fun c (i : Ix (b::Γ) c) => evalTerm M (extend ρ v) (liftSub σ c i)) =
    extend (fun c i => evalTerm M ρ (σ c i)) v := by
  funext c i
  cases i with
  | here => rfl
  | there i =>
    show evalTerm M (extend ρ v) ((σ c i).sub shift) = evalTerm M ρ (σ c i)
    rw [eval_sub]; rfl

theorem holds_sub (a : Form Γ) : ∀ {Δ} (σ : Sub Γ Δ) (ρ : Env Δ),
    Holds M ρ (a.sub σ) ↔ Holds M (fun b i => evalTerm M ρ (σ b i)) a := by
  induction a <;> intros <;> simp [Form.sub,Holds,eval_sub,lifted, *]

theorem holds_single {b : Slot} (a : Form (b::Γ)) (t : Term Γ b.sort) (ρ : Env Γ) :
    Holds M ρ (a.sub (single t)) ↔ Holds M (extend ρ (evalTerm M ρ t)) a := by
  rw [holds_sub]
  have e : (fun c (i : Ix (b::Γ) c) => evalTerm M ρ (single t c i)) =
      extend ρ (evalTerm M ρ t) := by funext c i; cases i <;> rfl
  rw [e]

theorem holds_wk (a : Form Γ) (ρ : Env Γ) (v) :
    Holds M (extend (b := b) ρ v) (wk a) ↔ Holds M ρ a :=
  holds_sub a shift _

theorem good_extend (h : Good M ρ) (v' : InRange M b v) :
    Good M (extend ρ (some v) : Env (b::_)) := by
  intro c i
  cases i with
  | here => exact ⟨_,rfl,v'⟩
  | there i => exact h _ i

theorem bind_fits {v : Nat} {c : Option Nat} {f : Nat → Option Nat} {a : Option Nat}
    (h : a.bind f = some v) (hf : ∀ x, f x = some v → Fits c v) : Fits c v := by
  obtain ⟨x,_,hx⟩ := Option.bind_eq_some_iff.mp h
  exact hf x hx

theorem clip_fits (h : clip c x = some v) : Fits c v := by
  obtain ⟨f,rfl⟩ := clip_some.mp h; exact f

theorem eval_bound (t : Term Γ s) (g : Good M ρ) (h : evalTerm M ρ t = some v) :
    Fits (M.cap s) v := by
  cases t with
  | var i => obtain ⟨_,e,r,_⟩ := g _ i; change ρ _ i = some v at h; rw [h] at e; cases e; exact r
  | num => exact clip_fits h
  | add | mul => exact bind_fits h (fun _ hx => bind_fits hx (fun _ => clip_fits))
  | _ => exact bind_fits h (fun _ => clip_fits)

theorem holds_mem_num {b : Slot} {n : Nat} {ρ : Env Γ} :
    Holds M ρ (.mem b (.num n)) ↔ InRange M b n := by
  constructor
  · rintro ⟨v,h,r⟩
    obtain ⟨_,rfl⟩ := clip_some.mp h
    exact r
  · intro r; exact ⟨n,clip_of_fits r.1,r⟩

/-! ## The calculus -/

/-- Finite exhaustion of a range: the cases `0..N`. -/
def caseConj (b : Slot) (a : Form (b::Γ)) : Nat → Form Γ
  | 0 => .imp (.mem b (.num 0)) (a.sub (single (.num 0)))
  | N+1 => .conj (caseConj b a N) (.imp (.mem b (.num (N+1))) (a.sub (single (.num (N+1)))))

abbrev Theory := {Γ : List Slot} → Form Γ → Prop

/-- Natural deduction. Quantifier instantiation (`allE`, `exI`) takes a
    derivation of `t ∈ b` as its second premise. -/
inductive D (T : Theory) : {Γ : List Slot} → List (Form Γ) → Form Γ → Type where
  | hyp (h : a ∈ H) : D T H a
  | law (h : T a) : D T H a
  | impI : D T (a::H) b → D T H (.imp a b)
  | impE : D T H (.imp a b) → D T H a → D T H b
  | conjI : D T H a → D T H b → D T H (.conj a b)
  | left : D T H (.conj a b) → D T H a
  | right : D T H (.conj a b) → D T H b
  | absurd : D T H .bot → D T H a
  | refl {b : Slot} {t : Term Γ b.sort} : D T H (.mem b t) → D T H (.eq t t)
  | strictL {s : SortId} {t u : Term Γ s} : D T H (.eq t u) → D T H (.mem (full s) t)
  | strictR {s : SortId} {t u : Term Γ s} : D T H (.eq t u) → D T H (.mem (full s) u)
  | substEq {b : Slot} {t u : Term Γ b.sort} (a : Form (b::Γ)) :
      D T H (.eq t u) → D T H (a.sub (single t)) → D T H (a.sub (single u))
  /-- A variable lies in the range of its own binder. -/
  | memVar (i : Ix Γ b) : D T H (.mem b (.var i))
  /-- Ranges grow with the grade. -/
  | memUp {s : SortId} {w w' : Nat} {t : Term Γ s} (le : w ≤ w') :
      D T H (.mem ⟨s,some w⟩ t) → D T H (.mem ⟨s,some w'⟩ t)
  | memFull {b : Slot} {t : Term Γ b.sort} : D T H (.mem b t) → D T H (.mem (full b.sort) t)
  /-- Ranges are initial segments: predecessors and summands stay inside. -/
  | memSucc {b : Slot} {t : Term Γ b.sort} : D T H (.mem b (.succ t)) → D T H (.mem b t)
  | memAdd {b : Slot} {t u : Term Γ b.sort} :
      D T H (.mem b (.add t u)) → D T H (.conj (.mem b t) (.mem b u))
  | memNum {b : Slot} {n k : Nat} (le : k ≤ n) : D T H (.mem b (.num n)) → D T H (.mem b (.num k))
  /-- Numeral computation, only for terms already shown to denote. -/
  | numSucc {s : SortId} {n : Nat} :
      D T H (.mem (full s) (.succ (.num n))) → D T H (.eq (.succ (.num (s := s) n)) (.num (n+1)))
  | numAdd {s : SortId} {n k : Nat} :
      D T H (.mem (full s) (.add (.num n) (.num k))) →
      D T H (.eq (.add (.num (s := s) n) (.num k)) (.num (n+k)))
  /-- Every range is an initial segment, so it contains `0`. -/
  | memZero {b : Slot} : D T H (.mem b (.num 0))
  /-- The inclusion is strict, and on a numeral that it carries into `N` it is that numeral. -/
  | memIota {t : Term Γ .K} : D T H (.mem (full .N) (.iota t)) → D T H (.mem (full .K) t)
  | numIota {n : Nat} :
      D T H (.mem (full .N) (.iota (.num n))) → D T H (.eq (.iota (.num n)) (.num (s := .N) n))
  | allI {a : Form (b::Γ)} : D T (H.map wk) a → D T H (.all b a)
  | allE {a : Form (b::Γ)} {t : Term Γ b.sort} :
      D T H (.all b a) → D T H (.mem b t) → D T H (a.sub (single t))
  | exI {a : Form (b::Γ)} {t : Term Γ b.sort} :
      D T H (a.sub (single t)) → D T H (.mem b t) → D T H (.ex b a)
  | exE {a : Form (b::Γ)} {c : Form Γ} : D T H (.ex b a) → D T (a :: H.map wk) (wk c) → D T H c
  /-- Carnap's rule for an exhausted range: a proof for each of `0..N`, and a
      proof that `N+1` is outside the range. -/
  | carnap {a : Form (b::Γ)} (N : Nat) :
      D T H (caseConj b a N) → D T H (.imp (.mem b (.num (N+1))) .bot) → D T H (.all b a)

def ValidTheory (T : Theory) (M : Stage) :=
  ∀ {Γ} {a : Form Γ}, T a → ∀ (ρ : Env Γ), Good M ρ → Holds M ρ a

theorem wk_hyps {H : List (Form Γ)} (h : ∀ a ∈ H, Holds M ρ a) :
    ∀ f ∈ H.map (wk (b := b)), Holds M (extend ρ v) f := by
  intro _ hf
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  exact (holds_wk ..).mpr (h a ha)

theorem holds_caseConj {b : Slot} (a : Form (b::Γ)) (ρ : Env Γ) (N : Nat) :
    Holds M ρ (caseConj b a N) ↔
      ∀ n, n ≤ N → Holds M ρ (.mem b (.num n)) → Holds M ρ (a.sub (single (.num n))) := by
  induction N with
  | zero =>
    constructor
    · intro h n le
      obtain rfl : n = 0 := by omega
      exact h
    · intro h; exact h 0 (Nat.le_refl 0)
  | succ N ih =>
    constructor
    · intro h n le
      rcases Nat.lt_or_ge n (N+1) with lt | ge
      · exact ih.mp h.1 n (by omega)
      · obtain rfl : n = N+1 := by omega
        exact h.2
    · intro h
      exact ⟨ih.mpr (fun n le => h n (by omega)),h (N+1) (Nat.le_refl _)⟩

/-- **Soundness.** In every stage, finite or not, in which the laws hold. -/
theorem sound {a : Form Γ} (d : D T H a) (model : ValidTheory T M) (ρ : Env Γ)
    (g : Good M ρ) (hyps : ∀ f ∈ H, Holds M ρ f) : Holds M ρ a := by
  induction d with
  | hyp h => exact hyps _ h
  | law h => exact model h ρ g
  | impI _ ih =>
    intro ha
    exact ih ρ g (by intro f hf; rcases List.mem_cons.mp hf with rfl|hf; exact ha; exact hyps _ hf)
  | impE _ _ ih jh => exact ih ρ g hyps (jh ρ g hyps)
  | conjI _ _ ih jh => exact ⟨ih ρ g hyps,jh ρ g hyps⟩
  | left _ ih => exact (ih ρ g hyps).1
  | right _ ih => exact (ih ρ g hyps).2
  | absurd _ ih => exact False.elim (ih ρ g hyps)
  | refl _ ih => obtain ⟨v,h,_⟩ := ih ρ g hyps; exact ⟨v,h,h⟩
  | strictL _ ih => obtain ⟨v,h,_⟩ := ih ρ g hyps; exact ⟨v,h,eval_bound _ g h,trivial⟩
  | strictR _ ih => obtain ⟨v,_,h⟩ := ih ρ g hyps; exact ⟨v,h,eval_bound _ g h,trivial⟩
  | substEq a _ _ ih jh =>
    obtain ⟨v,ht,hu⟩ := ih ρ g hyps
    apply (holds_single ..).mpr
    rw [hu,← ht]
    exact (holds_single ..).mp (jh ρ g hyps)
  | memVar i => exact g _ i
  | memUp le _ ih =>
    obtain ⟨v,h,c,r⟩ := ih ρ g hyps
    exact ⟨v,h,c,M.mono _ _ _ _ le r⟩
  | memFull _ ih => obtain ⟨v,h,c,_⟩ := ih ρ g hyps; exact ⟨v,h,c,trivial⟩
  | memSucc _ ih =>
    obtain ⟨v,h,r⟩ := ih ρ g hyps
    obtain ⟨x,hx,hc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := clip_some.mp hc
    exact ⟨x,hx,r.down (Nat.le_succ x)⟩
  | memAdd _ ih =>
    obtain ⟨v,h,r⟩ := ih ρ g hyps
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,hc⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,rfl⟩ := clip_some.mp hc
    exact ⟨⟨x,hx,r.down (Nat.le_add_right x y)⟩,⟨y,hy,r.down (Nat.le_add_left y x)⟩⟩
  | memNum le _ ih =>
    have r := holds_mem_num.mp (ih ρ g hyps)
    exact holds_mem_num.mpr (r.down le)
  | numSucc _ ih =>
    obtain ⟨v,h,_⟩ := ih ρ g hyps
    obtain ⟨x,hx,hc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := clip_some.mp hx
    obtain ⟨hf,rfl⟩ := clip_some.mp hc
    exact ⟨_,h,clip_of_fits hf⟩
  | numAdd _ ih =>
    obtain ⟨v,h,_⟩ := ih ρ g hyps
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,hc⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,rfl⟩ := clip_some.mp hx
    obtain ⟨_,rfl⟩ := clip_some.mp hy
    obtain ⟨hf,rfl⟩ := clip_some.mp hc
    exact ⟨_,h,clip_of_fits hf⟩
  | memZero => exact holds_mem_num.mpr (zero_inRange _ _)
  | memIota _ ih =>
    obtain ⟨v,h,_⟩ := ih ρ g hyps
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨x,hx,eval_bound _ g hx,trivial⟩
  | numIota _ ih =>
    obtain ⟨v,h,_⟩ := ih ρ g hyps
    obtain ⟨x,hx,hc⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := clip_some.mp hx
    obtain ⟨hf,rfl⟩ := clip_some.mp hc
    exact ⟨_,h,clip_of_fits hf⟩
  | allI _ ih => intro v hv; exact ih _ (good_extend g hv) (wk_hyps hyps)
  | allE _ _ ih jh =>
    obtain ⟨v,h,r⟩ := jh ρ g hyps
    apply (holds_single ..).mpr
    rw [h]
    exact ih ρ g hyps v r
  | exI _ _ ih jh =>
    obtain ⟨v,h,r⟩ := jh ρ g hyps
    exact ⟨v,r,h ▸ (holds_single ..).mp (ih ρ g hyps)⟩
  | exE _ _ ih jh =>
    obtain ⟨v,hv,ha⟩ := ih ρ g hyps
    apply (holds_wk _ _ (some v)).mp
    apply jh _ (good_extend g hv)
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ha
    · exact wk_hyps hyps _ hf
  | carnap N _ _ ih jh =>
    intro v hv
    have cs := (holds_caseConj ..).mp (ih ρ g hyps)
    by_cases le : v ≤ N
    · have hm := cs v le (holds_mem_num.mpr hv)
      have hs := (holds_single ..).mp hm
      simp only [evalTerm,clip_of_fits hv.1] at hs
      exact hs
    · exact False.elim (jh ρ g hyps (holds_mem_num.mpr (hv.down (by omega))))

def emptyEnv : Env [] := fun _ i => nomatch i

theorem good_empty : Good M emptyEnv := fun _ i => nomatch i

theorem sound_closed {a : Form []} (d : D T [] a) (model : ValidTheory T M) : Holds M emptyEnv a :=
  sound d model emptyEnv good_empty (by simp)

/-! ## Completeness, stage by stage

For a stage whose series are finite, the atomic diagram of the stage together
with the rules above proves exactly the closed sequents true in the stage,
for the whole first-order language. With the names removed this is the
standard fact that a finite structure whose elements all have names is
axiomatised by its diagram and the domain-closure rule; the work here is that
the closure rule is `carnap` and every instantiation goes through a
membership premise. -/

inductive GroundAtom where
  | mem (b : Slot) (t : Term [] b.sort)
  | eq {s : SortId} (t u : Term [] s)

def GroundAtom.form : GroundAtom → Form []
  | .mem b t => .mem b t | .eq t u => .eq t u

/-- The signed atomic diagram of a stage. -/
inductive Diagram (M : Stage) : {Γ : List Slot} → Form Γ → Prop where
  | pos (q : GroundAtom) (h : Holds M emptyEnv q.form) : Diagram M q.form
  | neg (q : GroundAtom) (h : ¬ Holds M emptyEnv q.form) : Diagram M (.imp q.form .bot)

theorem diagram_valid (M : Stage) : ValidTheory (Diagram M) M := by
  intro Γ a law
  cases law with
  | pos q h =>
    intro ρ _
    have e : ρ = emptyEnv := by funext b i; exact nomatch i
    subst e; exact h
  | neg q h =>
    intro ρ _
    have e : ρ = emptyEnv := by funext b i; exact nomatch i
    subst e; exact h

/-- Provable from the diagram under any hypotheses. -/
def Pr (M : Stage) (a : Form []) : Prop := ∀ H : List (Form []), Nonempty (D (Diagram M) H a)

theorem atom_dec (M : Stage) (q : GroundAtom) : Pr M q.form ∨ Pr M (.imp q.form .bot) := by
  by_cases h : Holds M emptyEnv q.form
  · exact .inl (fun _ => ⟨.law (.pos q h)⟩)
  · exact .inr (fun _ => ⟨.law (.neg q h)⟩)

theorem pr_mem_num (h : InRange M b n) : Pr M (.mem b (.num n)) :=
  fun _ => ⟨.law (Diagram.pos (.mem b (.num n)) (holds_mem_num.mpr h))⟩

theorem rf_mem_num (h : ¬ InRange M b n) : Pr M (.imp (.mem b (.num n)) .bot) :=
  fun _ => ⟨.law (Diagram.neg (.mem b (.num n)) (fun hh => h (holds_mem_num.mp hh)))⟩

/-- Largest member of a slot's range in a stage with finite series. -/
def Stage.top (M : Stage) (b : Slot) : Nat :=
  match M.cap b.sort, b.grade with
  | none, _ => 0
  | some c, none => c
  | some c, some w => match M.rng b.sort w with
    | none => c
    | some r => min c r

theorem top_spec (fin : ∀ s, (M.cap s).isSome) (b : Slot) (n : Nat) :
    InRange M b n ↔ n ≤ M.top b := by
  obtain ⟨s,g⟩ := b
  have fs := fin s
  cases hc : M.cap s with
  | none => rw [hc] at fs; cases fs
  | some c =>
    cases g with
    | none =>
      unfold InRange Stage.top
      simp only [hc,GradeFits,Fits,and_true]
    | some w =>
      cases hr : M.rng s w with
      | none =>
        unfold InRange Stage.top
        simp only [hc,hr,GradeFits,Fits,and_true]
      | some r =>
        unfold InRange Stage.top
        simp only [hc,hr,GradeFits,Fits]
        omega

theorem scan {P Q : Nat → Prop} (N : Nat) (h : ∀ n, n ≤ N → P n ∨ Q n) :
    (∀ n, n ≤ N → P n) ∨ ∃ n, n ≤ N ∧ Q n := by
  by_cases e : ∃ n, n ≤ N ∧ Q n
  · exact .inr e
  · left
    intro n le
    rcases h n le with p | q
    · exact p
    · exact False.elim (e ⟨n,le,q⟩)

theorem pr_caseConj {b : Slot} (a : Form [b]) (N : Nat)
    (h : ∀ n, n ≤ N → Pr M (.imp (.mem b (.num n)) (a.sub (single (.num n))))) :
    Pr M (caseConj b a N) := by
  induction N with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ N ih =>
    intro H
    obtain ⟨p⟩ := ih (fun n le => h n (by omega)) H
    obtain ⟨q⟩ := h (N+1) (Nat.le_refl _) H
    exact ⟨.conjI p q⟩

/-- `∀x ¬A` and `∃x A` are contradictory, with the bound variable as its own
    witness: `memVar` supplies the membership premise. -/
theorem exAllContra {b : Slot} {a : Form (b::Γ)} {H : List (Form Γ)} :
    Nonempty (D T H (.imp (.all b (.imp a .bot)) (.imp (.ex b a) .bot))) := by
  have key := lift_shift_single a
  refine ⟨.impI (.impI (.exE (c := .bot) (.hyp (List.mem_cons_self ..)) ?_))⟩
  have U : D T (a :: (Form.ex b a :: Form.all b (.imp a .bot) :: H).map wk)
      (Form.all b (.imp (a.sub (liftSub shift)) .bot)) :=
    .hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩))
  have I := D.allE U (.memVar .here)
  simp only [Form.sub] at I
  rw [key] at I
  exact .impE I (.hyp (List.mem_cons_self ..))

/-- Every closed instance of every formula is decided by the diagram. -/
theorem decides (fin : ∀ s, (M.cap s).isSome) (a : Form Γ) :
    ∀ σ : Sub Γ [], Pr M (a.sub σ) ∨ Pr M (.imp (a.sub σ) .bot) := by
  induction a with
  | bot => intro σ; exact .inr (fun _ => ⟨.impI (.hyp (List.mem_cons_self ..))⟩)
  | mem b t => intro σ; exact atom_dec M (.mem b (t.sub σ))
  | eq t u => intro σ; exact atom_dec M (.eq (t.sub σ) (u.sub σ))
  | imp a b iha ihb =>
    intro σ
    rcases ihb σ with pb | nb
    · exact .inl (fun H => (pb (a.sub σ :: H)).elim fun p => ⟨.impI p⟩)
    · rcases iha σ with pa | na
      · right; intro H
        obtain ⟨p⟩ := pa (Form.imp (a.sub σ) (b.sub σ) :: H)
        obtain ⟨n⟩ := nb (Form.imp (a.sub σ) (b.sub σ) :: H)
        exact ⟨.impI (.impE n (.impE (.hyp (List.mem_cons_self ..)) p))⟩
      · left; intro H
        obtain ⟨n⟩ := na (a.sub σ :: H)
        exact ⟨.impI (.absurd (.impE n (.hyp (List.mem_cons_self ..))))⟩
  | conj a b iha ihb =>
    intro σ
    rcases iha σ with pa | na
    · rcases ihb σ with pb | nb
      · left; intro H
        obtain ⟨p⟩ := pa H
        obtain ⟨q⟩ := pb H
        exact ⟨.conjI p q⟩
      · right; intro H
        obtain ⟨n⟩ := nb (Form.conj (a.sub σ) (b.sub σ) :: H)
        exact ⟨.impI (.impE n (.right (.hyp (List.mem_cons_self ..))))⟩
    · right; intro H
      obtain ⟨n⟩ := na (Form.conj (a.sub σ) (b.sub σ) :: H)
      exact ⟨.impI (.impE n (.left (.hyp (List.mem_cons_self ..))))⟩
  | all b a ih =>
    intro σ
    have inst : ∀ n, (a.sub (liftSub σ)).sub (single (.num n)) = a.sub (cons (.num n) σ) :=
      fun n => sub_lift_single a σ (.num n)
    rcases scan (P := fun n => Pr M ((a.sub (liftSub σ)).sub (single (.num n))))
        (Q := fun n => Pr M (.imp ((a.sub (liftSub σ)).sub (single (.num n))) .bot)) (M.top b)
        (fun n _ => by simp only [inst]; exact ih _) with allp | ⟨n,le,rf⟩
    · left
      have cs := pr_caseConj (M := M) (a.sub (liftSub σ)) (M.top b)
        (fun n le H => (allp n le (Form.mem b (.num n) :: H)).elim fun p => ⟨.impI p⟩)
      have stop : Pr M (.imp (.mem b (.num (M.top b + 1))) .bot) :=
        rf_mem_num (fun h => by have := (top_spec fin b _).mp h; omega)
      intro H
      obtain ⟨p⟩ := cs H
      obtain ⟨q⟩ := stop H
      exact ⟨.carnap (M.top b) p q⟩
    · right; intro H
      obtain ⟨r⟩ := rf (Form.all b (a.sub (liftSub σ)) :: H)
      obtain ⟨mn⟩ := pr_mem_num ((top_spec fin b n).mpr le) (Form.all b (a.sub (liftSub σ)) :: H)
      exact ⟨.impI (.impE r (.allE (.hyp (List.mem_cons_self ..)) mn))⟩
  | ex b a ih =>
    intro σ
    have inst : ∀ n, (a.sub (liftSub σ)).sub (single (.num n)) = a.sub (cons (.num n) σ) :=
      fun n => sub_lift_single a σ (.num n)
    rcases scan (P := fun n => Pr M (.imp ((a.sub (liftSub σ)).sub (single (.num n))) .bot))
        (Q := fun n => Pr M ((a.sub (liftSub σ)).sub (single (.num n)))) (M.top b)
        (fun n _ => by simp only [inst]; exact (ih _).symm) with allr | ⟨n,le,p⟩
    · right
      have cs := pr_caseConj (M := M) (Form.imp (a.sub (liftSub σ)) .bot) (M.top b)
        (fun n le H => (allr n le (Form.mem b (.num n) :: H)).elim fun p => ⟨.impI p⟩)
      have stop : Pr M (.imp (.mem b (.num (M.top b + 1))) .bot) :=
        rf_mem_num (fun h => by have := (top_spec fin b _).mp h; omega)
      intro H
      obtain ⟨p⟩ := cs H
      obtain ⟨q⟩ := stop H
      obtain ⟨c⟩ := exAllContra (T := Diagram M) (a := a.sub (liftSub σ)) (H := H)
      exact ⟨.impE c (.carnap (M.top b) p q)⟩
    · left; intro H
      obtain ⟨d⟩ := p H
      obtain ⟨mn⟩ := pr_mem_num ((top_spec fin b n).mpr le) H
      exact ⟨.exI d mn⟩

theorem diagram_sound {a : Form []} (d : D (Diagram M) H a) (hyps : ∀ f ∈ H, Holds M emptyEnv f) :
    Holds M emptyEnv a := sound d (diagram_valid M) emptyEnv good_empty hyps

/-- **Completeness for a stage with finite series**, for every closed sequent
    of the full language: derivable from the stage's atomic diagram exactly
    when true in the stage. -/
theorem stage_complete (fin : ∀ s, (M.cap s).isSome) {H : List (Form [])} {a : Form []} :
    Nonempty (D (Diagram M) H a) ↔ ((∀ f ∈ H, Holds M emptyEnv f) → Holds M emptyEnv a) := by
  have dec : ∀ f : Form [], Pr M f ∨ Pr M (.imp f .bot) := fun f => by
    have := decides fin f idSub
    rwa [Form.sub_id] at this
  constructor
  · rintro ⟨d⟩; exact diagram_sound d
  · intro entails
    rcases dec a with pa | na
    · exact pa H
    · apply Classical.byContradiction
      intro fail
      have affirm : ∀ f ∈ H, Holds M emptyEnv f := by
        intro f hf
        rcases dec f with yes | no
        · obtain ⟨d⟩ := yes []; exact diagram_sound d (by simp)
        · obtain ⟨d⟩ := no H
          exact False.elim (fail ⟨.absurd (.impE d (.hyp hf))⟩)
      obtain ⟨d⟩ := na H
      exact diagram_sound d affirm (entails affirm)

/-- Countermodel form, over a finite list of candidate stages. -/
inductive Cases (H : List (Form [])) (a : Form []) : List Stage → Prop where
  | nil : Cases H a []
  | cons : Nonempty (D (Diagram M) H a) → Cases H a Ms → Cases H a (M::Ms)

theorem bounded_countermodel {stages : List Stage} (fin : ∀ M ∈ stages, ∀ s, (M.cap s).isSome)
    (fail : ¬ Cases H a stages) :
    ∃ M ∈ stages, (∀ f ∈ H, Holds M emptyEnv f) ∧ ¬ Holds M emptyEnv a := by
  induction stages with
  | nil => exact False.elim (fail .nil)
  | cons M Ms ih =>
    by_cases h : Nonempty (D (Diagram M) H a)
    · obtain ⟨N,hn,rest⟩ := ih (fun N hN => fin N (List.mem_cons_of_mem _ hN))
        (fun e => fail (.cons h e))
      exact ⟨N,List.mem_cons_of_mem _ hn,rest⟩
    · rw [stage_complete (fin M (List.mem_cons_self ..))] at h
      exact ⟨M,List.mem_cons_self ..,Classical.not_imp.mp h⟩

/-! ## The graded theory of a short series

No axiom says that `K` is short. The laws are: a base segment `0..m` has
arrived at grade 0; at each permitted grade `w`, every event of grade `w` has
a successor at grade `w+1`; `2^x` of an event of `K` is an event of `N`. -/

def baseAx (m : Nat) : Form Γ := .mem (K 0) (.num m)

def successor (w : Nat) : Form Γ := .all (K w) (.ex (K (w+1))
  (.eq (.var .here) (.succ (@Term.var _ (K w) (.there .here)))))

def landing : Form Γ := .all (full .K) (.ex (full .N)
  (.eq (.var .here) (.expKN (.var (.there .here)))))

/-- Every event of `K` has a counterpart in `N`. -/
def inclusion : Form Γ := .all (full .K) (.ex (full .N)
  (.eq (.var .here) (.iota (.var (.there .here)))))

/-- `ok w`: the successor axiom at grade `w` may be used. -/
inductive T1 (m : Nat) (ok : Nat → Prop) : {Γ : List Slot} → Form Γ → Prop where
  | base : T1 m ok (baseAx m)
  | step (h : ok w) : T1 m ok (successor w)
  | exp : T1 m ok landing
  | incl : T1 m ok inclusion

/-- Graded addition at unit cost: the sum of two events of grade `w` is an
    event of grade `w+1`. Esenin-Volpin's premise (b) is the refusal of this. -/
def adder (w : Nat) : Form Γ := .all (K w) (.all (K w) (.ex (K (w+1))
  (.eq (.var .here) (.add (@Term.var _ (K w) (.there (.there .here)))
    (@Term.var _ (K w) (.there .here))))))

inductive AddStep (ok : Nat → Prop) : {Γ : List Slot} → Form Γ → Prop where
  | add (h : ok w) : AddStep ok (adder w)

inductive Plus (T U : Theory) : {Γ : List Slot} → Form Γ → Prop where
  | inl (h : T a) : Plus T U a
  | inr (h : U a) : Plus T U a

theorem valid_plus (hT : ValidTheory T M) (hU : ValidTheory U M) : ValidTheory (Plus T U) M := by
  intro Γ a law
  cases law with
  | inl h => exact hT h
  | inr h => exact hU h

/-- "The series `K` reaches `n`": some event of `K` is, as an event of `N`, the number `n`. -/
def reaches (n : Nat) : Form Γ := .ex (full .K) (.eq (.iota (.var .here)) (.num n))

/-- The postulate `T_1[θ]` adds outright. -/
inductive Short (θ : Nat) : {Γ : List Slot} → Form Γ → Prop where
  | intro : Short θ (.imp (reaches θ) .bot)

/-- Number of permitted grades strictly below `w`, with multiplicity. -/
def below : List Nat → Nat → Nat
  | [], _ => 0
  | g::G, w => (if g < w then 1 else 0) + below G w

theorem below_le : below G w ≤ G.length := by
  induction G with
  | nil => simp [below]
  | cons g G ih => simp only [below,List.length_cons]; split <;> omega

theorem below_mono (h : w ≤ w') : below G w ≤ below G w' := by
  induction G with
  | nil => simp [below]
  | cons g G ih => simp only [below]; split <;> split <;> omega

theorem below_step (h : g ∈ G) : below G g + 1 ≤ below G (g+1) := by
  induction G with
  | nil => cases h
  | cons x G ih =>
    simp only [below]
    rcases List.mem_cons.mp h with e | h
    · subst e
      have := below_mono (G := G) (Nat.le_add_right g 1)
      simp only [Nat.lt_irrefl,Nat.lt_succ_self,ite_true,ite_false]; omega
    · have := ih h
      split <;> split <;> omega

/-- The stage determined by a growth sequence `r` and the list `G` of grades
    whose step axioms are available: grade `w` is `0..r(below G w)`, the short
    series is `0..r(|G|)`, the long series is all of ℕ. -/
def stageOf (r : Nat → Nat) (hr : ∀ i j, i ≤ j → r i ≤ r j) (G : List Nat) : Stage where
  cap := fun s => match s with | .K => some (r G.length) | .N => none
  rng := fun s w => match s with | .K => some (r (below G w)) | .N => none
  mono := by
    intro s w w' n le h
    cases s with
    | N => trivial
    | K => exact Nat.le_trans h (hr _ _ (below_mono le))

theorem stageOf_cap_K : (stageOf r hr G).cap .K = some (r G.length) := rfl
theorem stageOf_cap_N : (stageOf r hr G).cap .N = none := rfl

theorem inRange_K (h : InRange (stageOf r hr G) (K w) v) : v ≤ r (below G w) := h.2

theorem inRange_K_intro (h : v ≤ r (below G w)) : InRange (stageOf r hr G) (K w) v :=
  ⟨Nat.le_trans h (hr _ _ below_le),h⟩

theorem t1_valid (hok : ∀ w, ok w → w ∈ G) (base : m ≤ r 0) (grow : ∀ i, r i + 1 ≤ r (i+1)) :
    ValidTheory (T1 m ok) (stageOf r hr G) := by
  intro Γ a law ρ _
  cases law with
  | base =>
    exact holds_mem_num.mpr (inRange_K_intro (Nat.le_trans base (hr _ _ (Nat.zero_le _))))
  | @step w hw =>
    intro v hv
    have hv2 := inRange_K hv
    have st := hr _ _ (below_step (hok _ hw))
    have gr := grow (below G w)
    have r1 : InRange (stageOf r hr G) (K (w+1)) (v+1) := inRange_K_intro (by omega)
    refine ⟨v+1,r1,v+1,rfl,?_⟩
    show clip (some (r G.length)) (v+1) = some (v+1)
    exact clip_of_fits r1.1
  | exp =>
    intro v _
    refine ⟨2^v,⟨trivial,trivial⟩,2^v,rfl,?_⟩
    show clip none (2^v) = some (2^v)
    exact clip_of_fits trivial
  | incl =>
    intro v _
    refine ⟨v,⟨trivial,trivial⟩,v,rfl,?_⟩
    show clip none v = some v
    exact clip_of_fits trivial

theorem add_valid (hok : ∀ w, ok w → w ∈ G) (grow : ∀ i, 2 * r i ≤ r (i+1)) :
    ValidTheory (AddStep ok) (stageOf r hr G) := by
  intro Γ a law ρ _
  cases law with
  | @add w hw =>
    intro x hx y hy
    have hx2 := inRange_K hx
    have hy2 := inRange_K hy
    have st := hr _ _ (below_step (hok _ hw))
    have gr := grow (below G w)
    have r1 : InRange (stageOf r hr G) (K (w+1)) (x+y) := inRange_K_intro (by omega)
    refine ⟨x+y,r1,x+y,rfl,?_⟩
    show clip (some (r G.length)) (x+y) = some (x+y)
    exact clip_of_fits r1.1

theorem reaches_bound (h : Holds (stageOf r hr G) emptyEnv (reaches n)) : n ≤ r G.length := by
  obtain ⟨v,hv,u,h1,h2⟩ := h
  have e1 : clip none v = some u := h1
  have e2 : clip none n = some u := h2
  obtain ⟨_,rfl⟩ := clip_some.mp e1
  obtain ⟨_,rfl⟩ := clip_some.mp e2
  exact hv.1

theorem short_valid (lt : r G.length < θ) : ValidTheory (Short θ) (stageOf r hr G) := by
  intro Γ a law ρ _
  cases law with
  | intro =>
    rintro ⟨v,hv,u,h1,h2⟩
    have e1 : clip none v = some u := h1
    have e2 : clip none θ = some u := h2
    obtain ⟨_,e1'⟩ := clip_some.mp e1
    obtain ⟨_,e2'⟩ := clip_some.mp e2
    have : v ≤ r G.length := hv.1
    omega

def linear (m : Nat) : Nat → Nat := fun i => m + i
theorem linear_mono (m : Nat) : ∀ i j, i ≤ j → linear m i ≤ linear m j := by
  intro i j h; unfold linear; omega

def doubling (m : Nat) : Nat → Nat := fun i => (m+1) * 2^i
theorem doubling_mono (m : Nat) : ∀ i j, i ≤ j → doubling m i ≤ doubling m j := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

/-- **The lower bound.** `X` is any further theory true in the stage
    `0..m+|G|`. A derivation, with cuts and with Carnap's rule, that `K`
    reaches `n` from the base `m` and successor axioms at the grades in `G`
    exists only if `n ≤ m + |G|`. With the names removed: a theory whose only
    range-extending axioms are `|G|` unit steps has a model of size `m + |G|`. -/
theorem t1_valid_linear {m : Nat} {G : List Nat} {ok : Nat → Prop} (hok : ∀ w, ok w → w ∈ G) :
    ValidTheory (T1 m ok) (stageOf (linear m) (linear_mono m) G) :=
  t1_valid (r := linear m) (hr := linear_mono m) hok (Nat.le_refl m) (fun i => Nat.le_refl (m+i+1))

theorem feasibility_lower_bound {m n : Nat} {G : List Nat} {X : Theory}
    (hX : ValidTheory X (stageOf (linear m) (linear_mono m) G))
    (d : D (Plus (T1 m (· ∈ G)) X) ([] : List (Form [])) (reaches n)) : n ≤ m + G.length :=
  reaches_bound (r := linear m) (hr := linear_mono m)
    (sound_closed d (valid_plus (t1_valid_linear (fun _ h => h)) hX))

/-- The general form, for any theory `X` and any growth sequence `r`: if `X`
    holds in the stage built from `r` and `G`, a derivation from `X` that `K`
    reaches `n` exists only if `n ≤ r |G|`. For graded exponentiation into `K`
    the sequence is a tower. -/
theorem growth_upper_bound {X : Theory} {r : Nat → Nat} {hr : ∀ i j, i ≤ j → r i ≤ r j}
    {G : List Nat} {n : Nat} (hX : ValidTheory X (stageOf r hr G))
    (d : D X ([] : List (Form [])) (reaches n)) : n ≤ r G.length :=
  reaches_bound (sound_closed d hX)

/-- The postulate "`K` does not reach `θ`" can be added without contradiction
    by any proof using fewer than `θ - m` distinct successor grades. -/
theorem short_consistent {m θ : Nat} {G : List Nat} (lt : m + G.length < θ) :
    ¬ Nonempty (D (Plus (T1 m (· ∈ G)) (Short θ)) ([] : List (Form [])) .bot) := by
  rintro ⟨d⟩
  exact sound_closed d
    (valid_plus (t1_valid_linear (fun _ h => h))
      (short_valid (r := linear m) (hr := linear_mono m) (G := G) lt))

/-- With addition granted at unit grade cost the bound is exponential, not
    linear: `n ≤ (m+1)·2^|G|`. -/
theorem doubling_grow (m i : Nat) : 2 * doubling m i ≤ doubling m (i+1) := by
  have e : (m+1) * (2^i * 2) = 2 * ((m+1) * 2^i) := by
    rw [Nat.mul_comm (2^i) 2,Nat.mul_left_comm]
  simp only [doubling,Nat.pow_succ]
  omega

theorem doubling_pos (m i : Nat) : 1 ≤ doubling m i :=
  Nat.mul_pos (Nat.succ_pos m) (Nat.two_pow_pos i)

theorem doubling_upper_bound {m n : Nat} {G : List Nat}
    (d : D (Plus (T1 m (· ∈ G)) (AddStep (· ∈ G))) ([] : List (Form [])) (reaches n)) :
    n ≤ (m+1) * 2^G.length :=
  reaches_bound (r := doubling m) (hr := doubling_mono m) (sound_closed d
    (valid_plus
      (t1_valid (r := doubling m) (hr := doubling_mono m) (fun _ h => h)
        (by simp [doubling])
        (fun i => by have := doubling_grow m i; have := doubling_pos m i; omega))
      (add_valid (r := doubling m) (hr := doubling_mono m) (fun _ h => h) (doubling_grow m))))

/-! ### The bounds are attained -/

/-- Transport membership along an equation. -/
def memEq {s : SortId} {t u : Term Γ s} (g : Option Nat) (e : D T H (.eq t u))
    (d : D T H (.mem ⟨s,g⟩ t)) : D T H (.mem ⟨s,g⟩ u) :=
  D.substEq (b := full s) (.mem ⟨s,g⟩ (@Term.var _ (full s) .here)) e d

/-- The successor arrow of 1981 as a derived rule: from `t ∈ K w` and the
    step axiom at `w`, `S t ∈ K (w+1)`. Each use costs one axiom leaf. -/
theorem step_term {T : Theory} {w : Nat} (law : ∀ {Γ}, T (successor (Γ := Γ) w))
    {Γ : List Slot} {H : List (Form Γ)} {t : Term Γ .K} (d : D T H (.mem (K w) t)) :
    Nonempty (D T H (.mem (K (w+1)) (.succ t))) := by
  have st : D T H (.ex (K (w+1)) (.eq (.var .here) (.succ (t.sub shift)))) :=
    D.allE (D.law law) d
  refine ⟨D.exE (c := .mem (K (w+1)) (.succ t)) st ?_⟩
  have h : D T (Form.eq (.var .here) (.succ (t.sub shift)) :: H.map wk)
      (.eq (@Term.var (K (w+1) :: Γ) (K (w+1)) .here) (.succ (t.sub shift))) :=
    .hyp (List.mem_cons_self ..)
  exact memEq (some (w+1)) h (.memVar .here)

/-- From `num n ∈ K w` and the step axiom at `w`: `num (n+1) ∈ K (w+1)`. -/
theorem step_num {T : Theory} (law : ∀ {Γ}, T (successor (Γ := Γ) w))
    (d : D T ([] : List (Form [])) (.mem (K w) (.num n))) :
    Nonempty (D T ([] : List (Form [])) (.mem (K (w+1)) (.num (n+1)))) := by
  obtain ⟨m1⟩ := step_term law d
  exact ⟨memEq (some (w+1)) (.numSucc (.memFull m1)) m1⟩

/-- `k` step axioms take the base `m` to `m+k`. -/
theorem chain (m k j : Nat) (le : j ≤ k) :
    Nonempty (D (T1 m (· < k)) ([] : List (Form [])) (.mem (K j) (.num (m+j)))) := by
  induction j with
  | zero => exact ⟨.law .base⟩
  | succ j ih =>
    obtain ⟨d⟩ := ih (by omega)
    exact step_num (.step (show j < k by omega)) d

theorem below_append (A B : List Nat) (w : Nat) : below (A ++ B) w = below A w + below B w := by
  induction A with
  | nil => simp [below]
  | cons a A ih => simp only [List.cons_append,below,ih]; omega

theorem below_range (N w : Nat) : below (List.range N) w = min N w := by
  induction N with
  | zero => simp [below]
  | succ N ih =>
    rw [List.range_succ,below_append,ih]
    simp only [below]
    split <;> omega

/-- **Exactness.** With successor axioms at the grades `0..k-1`, the numeral
    `n` is derivably an event of grade `w` exactly when `n ≤ m + min w k`. -/
theorem arrived_iff (m k w n : Nat) :
    Nonempty (D (T1 m (· < k)) ([] : List (Form [])) (.mem (K w) (.num n))) ↔
      n ≤ m + w ∧ n ≤ m + k := by
  constructor
  · rintro ⟨d⟩
    have v : ValidTheory (T1 m (· < k)) (stageOf (linear m) (linear_mono m) (List.range k)) :=
      t1_valid_linear (fun x h => List.mem_range.mpr h)
    have h := inRange_K (holds_mem_num.mp (sound_closed d v))
    rw [below_range] at h
    unfold linear at h
    omega
  · rintro ⟨hw,hk⟩
    obtain ⟨d⟩ := chain m k (min w k) (Nat.min_le_right ..)
    exact ⟨.memNum (by omega) (.memUp (Nat.min_le_left ..) d)⟩

/-- From `n ∈ K`, by the inclusion axiom: `K` reaches `n`. One axiom leaf. -/
theorem reaches_of_mem {T : Theory} (law : ∀ {Γ}, T (inclusion (Γ := Γ)))
    (d : D T ([] : List (Form [])) (.mem (full .K) (.num n))) :
    Nonempty (D T ([] : List (Form [])) (reaches n)) := by
  have st : D T ([] : List (Form [])) (.ex (full .N) (.eq (.var .here) (.iota (.num n)))) :=
    D.allE (D.law law) d
  have df : D T ([] : List (Form [])) (.mem (full .N) (.iota (.num n))) := by
    refine D.exE (c := .mem (full .N) (.iota (.num n))) st ?_
    exact .strictR (t := @Term.var [full .N] (full .N) .here) (.hyp (List.mem_cons_self ..))
  exact ⟨D.exI (b := full .K) (a := .eq (.iota (.var .here)) (.num n)) (t := .num n) (.numIota df) d⟩

/-- **Exactness for reaching.** With successor axioms at the grades `0..k-1`,
    "`K` reaches `n`" is derivable exactly when `n ≤ m + k`. -/
theorem reaches_iff (m k n : Nat) :
    Nonempty (D (T1 m (· < k)) ([] : List (Form [])) (reaches n)) ↔ n ≤ m + k := by
  constructor
  · rintro ⟨d⟩
    have v : ValidTheory (T1 m (· < k)) (stageOf (linear m) (linear_mono m) (List.range k)) :=
      t1_valid_linear (fun x h => List.mem_range.mpr h)
    have h := reaches_bound (r := linear m) (hr := linear_mono m) (sound_closed d v)
    simp [linear] at h; exact h
  · intro h
    obtain ⟨d⟩ := (arrived_iff m k k n).mpr ⟨h,h⟩
    exact reaches_of_mem .incl (.memFull d)

/-- With unit-cost addition, `k` adder axioms take the base `m` to `m·2^k`. -/
theorem doubling_chain (m k j : Nat) (le : j ≤ k) :
    Nonempty (D (Plus (T1 m (· < k)) (AddStep (· < k))) ([] : List (Form []))
      (.mem (K j) (.num (m * 2^j)))) := by
  induction j with
  | zero =>
    have e : m * 2^0 = m := by simp
    rw [e]; exact ⟨.law (.inl .base)⟩
  | succ j ih =>
    obtain ⟨d⟩ := ih (by omega)
    have i1 : D (Plus (T1 m (· < k)) (AddStep (· < k))) ([] : List (Form []))
        (.all (K j) (.ex (K (j+1)) (.eq (.var .here)
          (.add (.num (m * 2^j)) (@Term.var _ (K j) (.there .here)))))) :=
      D.allE (D.law (.inr (.add (show j < k by omega))) :
        D (Plus (T1 m (· < k)) (AddStep (· < k))) ([] : List (Form [])) (adder j)) d
    have st : D (Plus (T1 m (· < k)) (AddStep (· < k))) ([] : List (Form []))
        (.ex (K (j+1)) (.eq (.var .here) (.add (.num (m * 2^j)) (.num (m * 2^j))))) :=
      D.allE i1 d
    have e : m * 2^j + m * 2^j = m * 2^(j+1) := by
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    rw [← e]
    refine ⟨D.exE (c := .mem (K (j+1)) (.num (m * 2^j + m * 2^j))) st ?_⟩
    have h : D (Plus (T1 m (· < k)) (AddStep (· < k)))
        [Form.eq (.var .here) (.add (.num (s := .K) (m * 2^j)) (.num (m * 2^j)))]
        (.eq (@Term.var [K (j+1)] (K (j+1)) .here) (.add (.num (m * 2^j)) (.num (m * 2^j)))) :=
      .hyp (List.mem_cons_self ..)
    have m1 := memEq (some (j+1)) h (.memVar .here)
    exact memEq (some (j+1)) (.numAdd (.memFull m1)) m1

/-! ### Proof size

`laws d` counts the axiom leaves of a derivation. A derivation in the theory
with *every* grade permitted uses at most `laws d` of them. -/

def D.laws : D T H a → Nat
  | .hyp _ => 0
  | .law _ => 1
  | .memVar _ => 0
  | .impI d => d.laws
  | .impE d e => d.laws + e.laws
  | .conjI d e => d.laws + e.laws
  | .left d => d.laws
  | .right d => d.laws
  | .absurd d => d.laws
  | .refl d => d.laws
  | .strictL d => d.laws
  | .strictR d => d.laws
  | .substEq _ d e => d.laws + e.laws
  | .memUp _ d => d.laws
  | .memFull d => d.laws
  | .memSucc d => d.laws
  | .memAdd d => d.laws
  | .memNum _ d => d.laws
  | .numSucc d => d.laws
  | .numAdd d => d.laws
  | .memZero => 0
  | .memIota d => d.laws
  | .numIota d => d.laws
  | .allI d => d.laws
  | .allE d e => d.laws + e.laws
  | .exI d e => d.laws + e.laws
  | .exE d e => d.laws + e.laws
  | .carnap _ d e => d.laws + e.laws

/-- The grades of the step and adder axioms a derivation uses form a list no
    longer than its number of axiom leaves. -/
theorem restrict {X : (Nat → Prop) → Theory}
    (xmono : ∀ (ok ok' : Nat → Prop), (∀ w, ok w → ok' w) → ∀ (Γ : List Slot) (a : Form Γ), X ok a → X ok' a)
    (xfin : ∀ (Γ : List Slot) (a : Form Γ), X (fun _ => True) a → ∃ G : List Nat, G.length ≤ 1 ∧ X (· ∈ G) a)
    {a : Form Γ} (d : D (Plus (T1 m (fun _ => True)) (X (fun _ => True))) H a) :
    ∃ G : List Nat, G.length ≤ d.laws ∧
      ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → Nonempty (D (Plus (T1 m (· ∈ G')) (X (· ∈ G'))) H a) := by
  have bin : ∀ {n1 n2 : Nat} {P1 P2 Q : List Nat → Prop},
      (∃ G : List Nat, G.length ≤ n1 ∧ ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → P1 G') →
      (∃ G : List Nat, G.length ≤ n2 ∧ ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → P2 G') →
      (∀ G' : List Nat, P1 G' → P2 G' → Q G') →
      ∃ G : List Nat, G.length ≤ n1 + n2 ∧ ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → Q G' := by
    rintro n1 n2 P1 P2 Q ⟨G1,l1,p1⟩ ⟨G2,l2,p2⟩ f
    refine ⟨G1 ++ G2,by simp; omega,fun G' sub => f G' (p1 G' ?_) (p2 G' ?_)⟩
    · exact fun w h => sub w (List.mem_append.mpr (.inl h))
    · exact fun w h => sub w (List.mem_append.mpr (.inr h))
  have un : ∀ {n1 : Nat} {P1 Q : List Nat → Prop},
      (∃ G : List Nat, G.length ≤ n1 ∧ ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → P1 G') →
      (∀ G' : List Nat, P1 G' → Q G') →
      ∃ G : List Nat, G.length ≤ n1 ∧ ∀ G' : List Nat, (∀ w, w ∈ G → w ∈ G') → Q G' := by
    rintro n1 P1 Q ⟨G1,l1,p1⟩ f
    exact ⟨G1,l1,fun G' sub => f G' (p1 G' sub)⟩
  induction d with
  | hyp h => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.hyp h⟩⟩
  | memVar i => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.memVar i⟩⟩
  | law h =>
    cases h with
    | inl h =>
      cases h with
      | base => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.law (.inl .base)⟩⟩
      | exp => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.law (.inl .exp)⟩⟩
      | incl => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.law (.inl .incl)⟩⟩
      | @step w _ =>
        exact ⟨[w],Nat.le_refl _,fun G' sub => ⟨.law (.inl (.step (sub w (List.mem_cons_self ..))))⟩⟩
    | inr h =>
      obtain ⟨G,l,x⟩ := xfin _ _ h
      exact ⟨G,l,fun G' sub => ⟨.law (.inr (xmono _ _ sub _ _ x))⟩⟩
  | impI _ ih => exact un ih fun _ ⟨p⟩ => ⟨.impI p⟩
  | impE _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.impE p q⟩
  | conjI _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.conjI p q⟩
  | left _ ih => exact un ih fun _ ⟨p⟩ => ⟨.left p⟩
  | right _ ih => exact un ih fun _ ⟨p⟩ => ⟨.right p⟩
  | absurd _ ih => exact un ih fun _ ⟨p⟩ => ⟨.absurd p⟩
  | refl _ ih => exact un ih fun _ ⟨p⟩ => ⟨.refl p⟩
  | strictL _ ih => exact un ih fun _ ⟨p⟩ => ⟨.strictL p⟩
  | strictR _ ih => exact un ih fun _ ⟨p⟩ => ⟨.strictR p⟩
  | substEq a _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.substEq a p q⟩
  | memUp le _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memUp le p⟩
  | memFull _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memFull p⟩
  | memSucc _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memSucc p⟩
  | memAdd _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memAdd p⟩
  | memNum le _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memNum le p⟩
  | numSucc _ ih => exact un ih fun _ ⟨p⟩ => ⟨.numSucc p⟩
  | numAdd _ ih => exact un ih fun _ ⟨p⟩ => ⟨.numAdd p⟩
  | memZero => exact ⟨[],Nat.zero_le _,fun _ _ => ⟨.memZero⟩⟩
  | memIota _ ih => exact un ih fun _ ⟨p⟩ => ⟨.memIota p⟩
  | numIota _ ih => exact un ih fun _ ⟨p⟩ => ⟨.numIota p⟩
  | allI _ ih => exact un ih fun _ ⟨p⟩ => ⟨.allI p⟩
  | allE _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.allE p q⟩
  | exI _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.exI p q⟩
  | exE _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.exE p q⟩
  | carnap N _ _ ih jh => exact bin ih jh fun _ ⟨p⟩ ⟨q⟩ => ⟨.carnap N p q⟩

/-- Every formula true in all stages whose long series is all of ℕ, whatever
    the short series is. It contains the 1961 postulate Trad (`2^n` everywhere
    defined on `N`, `trad_exp_total`) and far more: total arithmetic on `N`,
    every true first-order sentence about `N`, every law of the partial
    operations on `K` that holds for every length of `K`. -/
def TradTruths : Theory :=
  fun {Γ} (a : Form Γ) => ∀ (M : Stage), M.cap .N = none → (∀ w, M.rng .N w = none) →
    ∀ (ρ : Env Γ), Good M ρ → Holds M ρ a

theorem tradTruths_valid : ValidTheory TradTruths (stageOf r hr G) :=
  fun h ρ g => h _ rfl (fun _ => rfl) ρ g

/-- **Feasibility from a resource bound.** Take the successor axiom at
    *every* grade, no axiom about the length of `K`, and as further axioms
    all of `TradTruths`. Any derivation that `K` reaches `n` has at least
    `n - m` axiom leaves. -/
theorem reach_needs_laws {m n : Nat}
    (d : D (Plus (T1 m (fun _ => True)) TradTruths) ([] : List (Form [])) (reaches n)) :
    n ≤ m + d.laws := by
  obtain ⟨G,l,p⟩ := restrict (X := fun _ => TradTruths) (fun _ _ _ _ _ h => h)
    (fun _ _ h => ⟨[],Nat.zero_le _,h⟩) d
  obtain ⟨d'⟩ := p G (fun _ h => h)
  have := feasibility_lower_bound (X := TradTruths) tradTruths_valid d'
  omega

/-- Two things `TradTruths` contains: the inclusion of `K` in `N` is total,
    and `N` has no last event. Neither shortens a proof that `K` reaches `n`. -/
theorem trad_iota_total :
    TradTruths (Γ := []) (.all (full .K) (.ex (full .N) (.eq (.var .here) (.iota (.var (.there .here)))))) := by
  intro M hN _ ρ _ v _
  refine ⟨v,⟨by show Fits (M.cap .N) v; rw [hN]; trivial,trivial⟩,v,rfl,?_⟩
  show clip (M.cap .N) v = some v
  rw [hN]; exact clip_of_fits trivial

/-- The 1961 postulate Trad, "`2^n` is everywhere defined in `N`", is among them. -/
theorem trad_exp_total :
    TradTruths (Γ := []) (.all (full .N) (.mem (full .N) (.expN (.var .here)))) := by
  intro M hN _ ρ _ v _
  refine ⟨2^v,?_,by show Fits (M.cap .N) (2^v); rw [hN]; trivial,trivial⟩
  show clip (M.cap .N) (2^v) = some (2^v)
  rw [hN]; exact clip_of_fits trivial

theorem trad_succ_total :
    TradTruths (Γ := []) (.all (full .N) (.mem (full .N) (.succ (.var .here)))) := by
  intro M hN _ ρ _ v _
  refine ⟨v+1,?_,by show Fits (M.cap .N) (v+1); rw [hN]; trivial,trivial⟩
  show clip (M.cap .N) (v+1) = some (v+1)
  rw [hN]; exact clip_of_fits trivial

/-- The same with unit-cost addition at every grade: at least `log₂(n/(m+1))`
    axiom leaves, and no more are needed (`doubling_chain`). -/
theorem reach_needs_laws_doubling
    {m n : Nat} (d : D (Plus (T1 m (fun _ => True)) (AddStep (fun _ => True))) ([] : List (Form [])) (reaches n)) :
    n ≤ (m+1) * 2^d.laws := by
  obtain ⟨G,l,p⟩ := restrict (X := AddStep)
    (fun _ _ sub _ _ h => by cases h with | add h => exact .add (sub _ h))
    (fun _ _ h => by cases h with | @add w _ => exact ⟨[w],Nat.le_refl _,.add (List.mem_cons_self ..)⟩) d
  obtain ⟨d'⟩ := p G (fun _ h => h)
  have := doubling_upper_bound d'
  exact Nat.le_trans this (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))

/-! ## What truth in all finite stages does not give

Every stage with a finite short series satisfies "`K` has a last event". The
calculus does not prove it, from the graded theory or from nothing: the stage
in which both series are all of ℕ is a model. So derivability is strictly
weaker than truth in all finite stages, and no completeness theorem against
the class of finite stages alone can hold for a calculus sound in ℕ. -/

def hasLast : Form [] :=
  .imp (.all (full .K) (.mem (full .K) (.succ (.var .here)))) .bot

theorem hasLast_finite (M : Stage) (fin : (M.cap .K).isSome) : Holds M emptyEnv hasLast := by
  intro h
  cases hc : M.cap .K with
  | none => rw [hc] at fin; cases fin
  | some c =>
    have hin : InRange M (full .K) c := ⟨by show Fits (M.cap .K) c; rw [hc]; exact Nat.le_refl c,trivial⟩
    obtain ⟨v,hv,_⟩ := h c hin
    have e : clip (M.cap .K) (c+1) = some v := hv
    obtain ⟨f,_⟩ := clip_some.mp e
    rw [hc] at f
    exact Nat.not_succ_le_self c f

/-- Both series are all of ℕ, and so is every grade. -/
def unbounded : Stage where
  cap := fun _ => none
  rng := fun _ _ => none
  mono := fun _ _ _ _ _ _ => trivial

theorem t1_valid_unbounded : ValidTheory (T1 m ok) unbounded := by
  intro Γ a law ρ _
  cases law with
  | base => exact holds_mem_num.mpr ⟨trivial,trivial⟩
  | step _ =>
    intro v _
    exact ⟨v+1,⟨trivial,trivial⟩,v+1,rfl,clip_of_fits (c := none) trivial⟩
  | exp =>
    intro v _
    exact ⟨2^v,⟨trivial,trivial⟩,2^v,rfl,clip_of_fits (c := none) trivial⟩
  | incl =>
    intro v _
    exact ⟨v,⟨trivial,trivial⟩,v,rfl,clip_of_fits (c := none) trivial⟩

theorem hasLast_underivable {m : Nat} {ok : Nat → Prop} : ¬ Nonempty (D (T1 m ok) [] hasLast) := by
  rintro ⟨d⟩
  exact sound_closed d t1_valid_unbounded
    (fun v _ => ⟨v+1,clip_of_fits (c := none) trivial,trivial,trivial⟩)

/-! ## Negative controls -/

namespace Teeth

/-- Series `0..1`, grade 0 is `{0}`. -/
def tiny : Stage where
  cap := fun _ => some 1
  rng := fun _ w => some w
  mono := fun _ _ _ _ le h => Nat.le_trans h le

/-- The printed rule of wave one instantiated a graded universal at any term
    that denotes. On `tiny` both of its premises hold at `t = S 0` and its
    conclusion `S 0 = 0` fails. The membership premise of `D.allE` is false
    there, so the rule above cannot be applied. -/
theorem closed_term_escape :
    Holds tiny emptyEnv (.all (K 0) (.eq (.var .here) (.num 0))) ∧
    Holds tiny emptyEnv (.mem (full .K) (.succ (.num 0))) ∧
    ¬ Holds tiny emptyEnv (.eq (.succ (.num (s := .K) 0)) (.num 0)) ∧
    ¬ Holds tiny emptyEnv (.mem (K 0) (.succ (.num 0))) := by
  have one : evalTerm tiny emptyEnv (.succ (.num (s := .K) 0)) = some 1 := by
    show (clip (some 1) 0).bind (fun x => clip (some 1) (x+1)) = some 1
    rw [clip_of_fits (c := some 1) (Nat.zero_le 1)]
    exact clip_of_fits (c := some 1) (Nat.le_refl 1)
  have zero : evalTerm tiny emptyEnv (.num (s := .K) 0) = some 0 :=
    clip_of_fits (c := some 1) (Nat.zero_le 1)
  refine ⟨?_,⟨1,one,Nat.le_refl 1,trivial⟩,?_,?_⟩
  · intro v hv
    have : v ≤ 0 := hv.2
    obtain rfl : v = 0 := by omega
    exact ⟨0,rfl,clip_of_fits (c := some 1) (Nat.zero_le 1)⟩
  · rintro ⟨v,h1,h2⟩
    rw [one] at h1; rw [zero] at h2
    cases h1; cases h2
  · rintro ⟨v,h1,_,h2⟩
    rw [one] at h1; cases h1
    exact Nat.not_succ_le_self 0 h2

/-- An ungraded successor axiom (witness at the same grade) fails in every
    stage whose grade-`w` range has a last element. -/
def flatStep (w : Nat) : Form [] := .all (K w) (.ex (K w)
  (.eq (.var .here) (.succ (@Term.var _ (K w) (.there .here)))))

theorem flat_step_fails : ¬ Holds tiny emptyEnv (flatStep 1) := by
  intro h
  obtain ⟨y,hy,u,h1,h2⟩ := h 1 ⟨Nat.le_refl 1,Nat.le_refl 1⟩
  have e : clip (some 1) (1+1) = some u := h2
  obtain ⟨f,_⟩ := clip_some.mp e
  exact Nat.not_succ_le_self 1 f

/-- Total exponentiation inside `K`, even graded, fails: at the stage
    `K = 0..10`, `N = 0..16`, base 4, grade 0, the input 4 needs `2^4 = 16` in `K`. -/
def expKStep (w : Nat) : Form [] := .all (K w) (.ex (K (w+1))
  (.eq (.iota (.var .here)) (.expKN (.var (.there .here)))))

def small : Stage where
  cap := fun s => match s with | .K => some 10 | .N => some 16
  rng := fun _ w => some (4+w)
  mono := fun _ _ _ _ le h => Nat.le_trans h (Nat.add_le_add_left le 4)

theorem expK_plus_one_fails : ¬ Holds small emptyEnv (expKStep 0) := by
  intro h
  obtain ⟨y,hy,u,h1,h2⟩ := h 4 ⟨(by decide : 4 ≤ 10),(by decide : 4 ≤ 4+0)⟩
  have hy' : y ≤ 10 := hy.1
  have e1 : clip (some 16) y = some u := h1
  have e2 : clip (some 16) (2^4) = some u := h2
  obtain ⟨_,e1'⟩ := clip_some.mp e1
  obtain ⟨_,e2'⟩ := clip_some.mp e2
  have : (2:Nat)^4 = 16 := by decide
  omega

end Teeth
end Feasnum.Graded
