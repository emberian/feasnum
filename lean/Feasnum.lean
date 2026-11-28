import Feasnum.MsptSemantics
import Feasnum.Sazonov
import Feasnum.Parikh
import Feasnum.RangeAudit

/-- A negative control is a positive kernel proof of the stated failure. -/
local macro "#tooth " witness:term " against " claim:term : command =>
  `(example : $claim := $witness)

namespace Feasnum
open Mspt in
#tooth Teeth.unguarded_allE_fails against
  Nonempty (Teeth.Unguarded 0 [] (.defined Teeth.overflow)) ∧
    ¬ Holds ⟨10,16⟩ 0 emptyEnv (.defined Teeth.overflow)

open Mspt in
#tooth ⟨⟨Teeth.plantedExp⟩,Teeth.expK_plus_one_fails⟩ against
  Nonempty (D (fun a => a = Teeth.expKStep 0) 4 ([] : List (Form [])) (Teeth.expKStep 0)) ∧
    ¬ Holds ⟨10,16⟩ 4 emptyEnv (Teeth.expKStep 0)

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

#print axioms Mspt.lpt_sound
#print axioms Mspt.mspt_graded_sound
#print axioms Mspt.derivation_wdc
#print axioms Mspt.recorded_edge
#print axioms Mspt.wdc
#print axioms Mspt.Ground.solve
#print axioms Mspt.lpt_completeness
#print axioms Mspt.bounded_countermodel
#print axioms Mspt.t1_model
#print axioms Mspt.t1_analogue_consistent
#print axioms Mspt.t1_consistent_at_proof_weight
#print axioms Mspt.twice_successor
#print axioms Mspt.Teeth.unguarded_allE_fails
#print axioms Mspt.Teeth.expK_plus_one_fails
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
#print axioms RangeAudit.groundEscape
#print axioms RangeAudit.rangeExtensionFails
#print axioms RangeAudit.iterIff
#print axioms RangeAudit.chainBound
#print axioms RangeAudit.fixedExclusion
end Feasnum
