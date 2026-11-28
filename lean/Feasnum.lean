import Feasnum.Graded
import Feasnum.Sazonov
import Feasnum.Parikh
import Feasnum.ZfTransfer

/-- A negative control is a positive kernel proof of the stated failure. -/
local macro "#tooth " witness:term " against " claim:term : command =>
  `(example : $claim := $witness)

namespace Feasnum
open Graded in
#tooth Teeth.closed_term_escape against
  Holds Teeth.tiny emptyEnv (.all (K 0) (.eq (.var .here) (.num 0))) ∧
    Holds Teeth.tiny emptyEnv (.mem (full .K) (.succ (.num 0))) ∧
    ¬ Holds Teeth.tiny emptyEnv (.eq (.succ (.num (s := .K) 0)) (.num 0)) ∧
    ¬ Holds Teeth.tiny emptyEnv (.mem (K 0) (.succ (.num 0)))

open Graded in
#tooth Teeth.flat_step_fails against ¬ Holds Teeth.tiny emptyEnv (Teeth.flatStep 1)

open Graded in
#tooth Teeth.expK_plus_one_fails against ¬ Holds Teeth.small emptyEnv (Teeth.expKStep 0)

open Graded in
#tooth (fun M fin => ⟨hasLast_finite M fin,hasLast_underivable⟩) against
  ∀ (M : Stage), (M.cap .K).isSome →
    Holds M emptyEnv hasLast ∧ ¬ Nonempty (D (T1 0 (fun _ => True)) [] hasLast)

open Graded in
#tooth ⟨doubling_chain 1 2 2 (Nat.le_refl 2),
    fun h => absurd ((arrived_iff 1 2 2 4).mp h).1 (by decide)⟩ against
  Nonempty (D (Plus (T1 1 (· < 2)) (AddStep (· < 2))) ([] : List (Form []))
      (.mem (K 2) (.num (1 * 2^2)))) ∧
    ¬ Nonempty (D (T1 1 (· < 2)) ([] : List (Form [])) (.mem (K 2) (.num 4)))

open Sazonov in
#tooth Teeth.cut_breaks_bound against maxLeafSize Teeth.cutFive < 2^5

open Parikh in
#tooth Teeth.printed_intervals_omit_zero against
  ∀ i, ¬ ∃ j < i, threshold j ≤ 0 ∧ 0 < threshold (j+1)

open Parikh in
#tooth Teeth.zero_charge_refutation against
  ¬ ∃ F : Nat → Prop, F 0 ∧ (F 0 → F 1) ∧ (F 1 → F 2) ∧ (F 2 → F 3) ∧ ¬ F 3

open Parikh in
#tooth Teeth.rank_zero_witness against
  ∃ d : Teeth.Jump [] 0 128 1 15, Teeth.matrixQuantifiers d = 0 ∧ 1 * (15*(15+1)/2) < 128

#print axioms Graded.sound
#print axioms Graded.stage_complete
#print axioms Graded.bounded_countermodel
#print axioms Graded.feasibility_lower_bound
#print axioms Graded.short_consistent
#print axioms Graded.arrived_iff
#print axioms Graded.reaches_iff
#print axioms Graded.growth_upper_bound
#print axioms Graded.step_term
#print axioms Graded.reach_needs_laws
#print axioms Graded.doubling_upper_bound
#print axioms Graded.doubling_chain
#print axioms Graded.reach_needs_laws_doubling
#print axioms Graded.hasLast_finite
#print axioms Graded.hasLast_underivable
#print axioms Graded.Teeth.closed_term_escape
#print axioms Graded.Teeth.flat_step_fails
#print axioms Graded.Teeth.expK_plus_one_fails
#print axioms Sazonov.feas0_nat_sound
#print axioms Sazonov.base_sound
#print axioms Sazonov.main_cutoff
#print axioms Sazonov.feas_metatheorem
#print axioms Sazonov.m_numeral_lower_bound
#print axioms Sazonov.s_zero
#print axioms Sazonov.not_s_ten
#print axioms Sazonov.m_zero
#print axioms Sazonov.m_successor
#print axioms Sazonov.Teeth.cut_size
#print axioms Sazonov.Teeth.cut_breaks_bound
#print axioms Parikh.missed_point
#print axioms Parikh.interval_countermodel
#print axioms Parikh.sylvester_four
#print axioms Parikh.copies_le
#print axioms Parikh.W_zero
#print axioms Parikh.W_one
#print axioms Parikh.W_mono
#print axioms Parikh.leaf_copying
#print axioms Parikh.parikh_22a
#print axioms Parikh.parikh_22b
#print axioms Parikh.Teeth.printed_intervals_omit_zero
#print axioms Parikh.ground_conservation_22a
#print axioms Parikh.ground_conservation_22b
#print axioms Parikh.Teeth.zero_charge_witness
#print axioms Parikh.Teeth.zero_charge_refutation
#print axioms Parikh.Teeth.jump_sound
#print axioms Parikh.Teeth.rank_zero_witness
#print axioms ZfTransfer.star_cut_iff
#print axioms ZfTransfer.star_coarser_at_top
#print axioms ZfTransfer.incoming_identity
#print axioms ZfTransfer.q_gives_coext_replacement
#print axioms ZfTransfer.sim_deg
#print axioms ZfTransfer.sim_iff_ext
#print axioms ZfTransfer.empty_seeds_identified
#print axioms ZfTransfer.replacement_iff
#print axioms ZfTransfer.fixed_cost_iff
#print axioms ZfTransfer.T_graded_iff
#print axioms ZfTransfer.T_no_fixed_cost
#print axioms ZfTransfer.singleton_image_escapes
#print axioms ZfTransfer.cut_replacement_iff
#print axioms ZfTransfer.sp1_fails
#print axioms ZfTransfer.sp2_fails
#print axioms ZfTransfer.sp1_exi
#print axioms ZfTransfer.sp2_uni
#print axioms ZfTransfer.ext_reduction
#print axioms ZfTransfer.ext_schema_collapse
#print axioms ZfTransfer.ca_ext_iff
#print axioms ZfTransfer.ca_least_weight
end Feasnum
