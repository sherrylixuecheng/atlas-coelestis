import Coelestis.ContinuumMechanics.MaterialVolumeChangeVariables

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open MeasureTheory Set

example (q : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, q x) = ∫ x in Set.Icc (0 : ℝ) 1, q x * 1 := by
  simp

example (U : Set ℝ) (hU : MeasurableSet U) (q : ℝ → ℝ) :
    (∫ x in id '' U, q x) =
      ∫ a in U, q (id a) * (ContinuousLinearMap.id ℝ ℝ).det := by
  apply material_volume_change_variables volume U hU id (fun _ => ContinuousLinearMap.id ℝ ℝ)
  · intro a _
    exact (hasFDerivAt_id a).hasFDerivWithinAt
  · exact Set.injOn_id _
  · intro a _
    simp

end Coelestis.ContinuumMechanics
