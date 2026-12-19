import Coelestis.QuantumFieldTheory.WeinbergWittenPacketCharge

/-! QF-22 packet sum rule on a normalized packet concentrated at the forward point. -/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : (fun _ : ℝ => (3 : ℂ)) 0 = 3 := by
  refine forward_value_of_localized_charge_packets (fun _ => Measure.dirac (0 : ℝ))
    (fun _ => inferInstance) 0 (fun n => ((n : ℝ) + 1)⁻¹) ?_ ?_
    (fun _ : ℝ => (3 : ℂ)) continuousAt_const
    (fun _ => integrable_const _) 3 (fun _ => ?_)
  · apply Filter.Tendsto.comp tendsto_inv_atTop_zero
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  · intro n
    rw [ae_iff, Measure.dirac_apply]
    simp <;> positivity
  · simp

end Coelestis.QuantumFieldTheory
