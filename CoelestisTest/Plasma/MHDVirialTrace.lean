import Coelestis.Plasma.MHDVirialTrace

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace Coelestis.Plasma

example : (∑ i, mhdStress 1 2 (fun _ ↦ 1) i i) = 15 / 2 := by
  rw [mhdStress_trace _ _ _ (by norm_num)]
  norm_num

example : ∀ᵐ x ∂(Measure.dirac (0 : ℝ)), (fun _ : ℝ ↦ (0 : ℝ)) x = 0 ∧
    ∀ i : Fin 3, (fun (_ : ℝ) (_ : Fin 3) ↦ (0 : ℝ)) x i = 0 := by
  apply mhd_ae_zero_of_zero_virial _ 1 _ _ (by norm_num)
  · exact Filter.Eventually.of_forall (by simp)
  · simp [mhdStress]
  · simp [mhdStress]

end Coelestis.Plasma
