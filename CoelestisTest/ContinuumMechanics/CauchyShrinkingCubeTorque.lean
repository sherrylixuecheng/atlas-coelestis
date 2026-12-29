import Coelestis.ContinuumMechanics.CauchyShrinkingCubeTorque

/-! A spatially varying traction gives a nonzero limiting single-face moment. A
constant isotropic traction satisfies the full limiting balance hypotheses. -/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Matrix Topology

namespace Coelestis.ContinuumMechanics

private noncomputable abbrev faceMeasure : Measure Unit := Measure.dirac ()

example : Tendsto
    (fun ε : ℝ => ∫ _ : Unit, cauchyAxis 0 ⨯₃ (cauchyAxis 1 + ε • cauchyAxis 2) ∂faceMeasure)
      (𝓝[>] 0) (𝓝 (cauchyAxis 2)) := by
  let T (v : Fin 3 → ℝ) := cauchyAxis 1 + v 0 • cauchyAxis 2
  have hT : Continuous T := continuous_const.add ((continuous_apply 0).smul continuous_const)
  have h := cauchy_shrinking_face_moment faceMeasure (0 : Fin 3 → ℝ)
    (fun _ : Unit => cauchyAxis 0) continuous_const T hT
  have hCross : cauchyAxis 0 ⨯₃ cauchyAxis 1 = cauchyAxis 2 := by
    funext i
    fin_cases i <;> norm_num [cauchyAxis, cross_apply, Pi.single_apply]
  have hAxis : cauchyAxis 0 0 = 1 := by simp [cauchyAxis]
  simpa [T, faceMeasure, integral_const, hAxis, hCross, Pi.smul_apply, smul_eq_mul] using h

example : cauchyTractionCouple (fun n => (2 : ℝ) • n) = 0 := by
  have hCross (v : Fin 3 → ℝ) : v ⨯₃ ((2 : ℝ) • v) = 0 := by
    rw [map_smul, cross_self, smul_zero]
  refine cauchy_local_couple_from_shrinking_cube faceMeasure 0
    (fun i _ => cauchyAxis i) (fun i _ => -cauchyAxis i)
    (fun _ => continuous_const) (fun _ => continuous_const) ?_ ?_
    (fun n _ => (2 : ℝ) • n) (fun _ => continuous_const)
    (fun i => smul_neg _ _) (fun _ => 0) 0 ?_ ?_
  · intro i
    simp [faceMeasure, integral_const]
  · intro i
    simp [faceMeasure, integral_const]
  · simp
  · apply Filter.Eventually.of_forall
    intro ε
    simp [hCross]

end Coelestis.ContinuumMechanics
