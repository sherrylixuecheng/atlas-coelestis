import Coelestis.QuantumFieldTheory.AffineFaddeevPopov

/-! Known-answer checks for `AffineFaddeevPopov`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Set

example : ∃! x : ℝ, x + 3 = 0 :=
  affine_faddeevPopov_unique_slice (LinearEquiv.refl ℝ ℝ) 3

example : (∫ x : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (x + 3)) = 1 := by
  have hN : (∫ x : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x) = 1 := by
    change (∫ x : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x) = 1
    rw [integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]
    norm_num
  simpa using affine_faddeevPopov_insertion volume (LinearEquiv.refl ℝ ℝ) 3 _ hN

end Coelestis.QuantumFieldTheory
