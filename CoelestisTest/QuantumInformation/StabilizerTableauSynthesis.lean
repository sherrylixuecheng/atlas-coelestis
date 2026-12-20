import CoelestisStatements.QuantumInformation.StabilizerTableauSynthesis

/-! QI-125 smoke test for the finite tableau synthesis assembly. -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

example (n : ℕ) :
    ∃ G : List (GkGate n), G.length ≤ 0 * (5 * n) := by
  refine ⟨[], ?_⟩
  simp

#check GkTableau.synthesize
#check GkTableau.synthesize_of_row_support

#check GkTableau.pivots_injective
#check GkTableau.generator_count_le_qubits
#check GkTableau.synthesize_capacity_bound
#check GkTableau.synthesize_of_row_support_capacity_bound
#check GkTableau.recursive_head_tail_length_assembly
#check GkTableau.recursive_head_tail_assembly_of_positive_rows
#check gk_canonical_stage_plan_synthesis
#check GkTableau.synthesize_of_canonical_stage_plan

#check GkTableau.pivot_normal_forms_injective

#check GkTableau.synthesize_rows_injective

#check GkTableau.synthesize_capacity_rows_injective

#check GkTableau.synthesize_of_row_support_capacity_rows_injective

#check gk_canonical_stage_plan_synthesis_injective

end Coelestis.QuantumInformation
