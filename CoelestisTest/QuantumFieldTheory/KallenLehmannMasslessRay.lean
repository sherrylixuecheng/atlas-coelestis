import Coelestis.QuantumFieldTheory.KallenLehmannMasslessRay

set_option autoImplicit false
open Set MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- The reference open-ray measure has unit mass over one logarithmic unit,
so the classification allows a nonzero measure. -/
example : ((volume : Measure ℝ).map Real.exp) (Icc (1 : ℝ) (Real.exp 1)) = 1 := by
  rw [Measure.map_apply Real.continuous_exp.measurable measurableSet_Icc]
  have he : Real.exp ⁻¹' Icc (1 : ℝ) (Real.exp 1) = Icc 0 1 := by
    ext x
    change (1 ≤ Real.exp x ∧ Real.exp x ≤ Real.exp 1) ↔ (0 ≤ x ∧ x ≤ 1)
    rw [← Real.exp_zero, Real.exp_le_exp, Real.exp_le_exp]
  rw [he]
  norm_num [Real.volume_Icc]

end Coelestis.QuantumFieldTheory
