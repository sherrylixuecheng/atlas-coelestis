import Coelestis.VibrationRotation.RigidMotionZeroModes

/-!
# Tests for the rigid-motion zero modes (VR-24, extension of VR-01)

* Known answer: the rotation mode about `e_z` moves an atom at `e_x` along `e_y`.
* Non-vacuity: a constant potential with three atoms at `0`, `e_x`, `e_y` satisfies every
  hypothesis of the `3N − 6` and `3N − 5` bounds together.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation.Test

open Matrix Coelestis.VibrationRotation

/-- Three atoms at `0`, `e_x` and `e_y`. -/
private noncomputable def triangle : Fin 3 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0]]

/-- Known answer: `e_z × e_x = e_y`. -/
example : rigidMode triangle (0, ![0, 0, 1]) 1 = ![0, 1, 0] := by
  ext i
  fin_cases i <;> simp [rigidMode, triangle, cross_apply]

/-- Known answer: a pure translation moves every atom by `c`. -/
example (c : Fin 3 → ℝ) : rigidMode triangle (c, 0) 2 = c := by
  simp [rigidMode]

private theorem triangle_not_collinear :
    ∃ a b d : Fin 3, (triangle b - triangle a) ⨯₃ (triangle d - triangle a) ≠ 0 := by
  refine ⟨0, 1, 2, ?_⟩
  intro h
  have h2 := congrFun h 2
  simp [triangle, cross_apply] at h2

/-- The constant potential `V = 0`. -/
private noncomputable def zeroPotential : (Fin 3 → Fin 3 → ℝ) → ℝ := fun _ => 0

private theorem zeroPotential_fderiv :
    fderiv ℝ zeroPotential = fun _ => (0 : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ) :=
  fderiv_fun_const 0

/-- Non-vacuity: all hypotheses of the `3N − 6` bound hold together. -/
example : Module.finrank ℝ
    (LinearMap.range (fderiv ℝ (fderiv ℝ zeroPotential) triangle).toLinearMap) ≤ 3 * 3 - 6 :=
  finrank_range_hessian_le_of_not_collinear zeroPotential triangle
    (differentiable_const 0)
    (by rw [zeroPotential_fderiv]; exact differentiableAt_const _)
    (by rw [zeroPotential_fderiv])
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    triangle_not_collinear

/-- Non-vacuity: all hypotheses of the `3N − 5` bound hold together. -/
example : Module.finrank ℝ
    (LinearMap.range (fderiv ℝ (fderiv ℝ zeroPotential) triangle).toLinearMap) ≤ 3 * 3 - 5 :=
  finrank_range_hessian_le_of_ne zeroPotential triangle
    (differentiable_const 0)
    (by rw [zeroPotential_fderiv]; exact differentiableAt_const _)
    (by rw [zeroPotential_fderiv])
    (fun _ _ => rfl)
    (fun _ _ _ => rfl)
    ⟨0, 1, by
      intro h
      have h0 := congrFun h 0
      simp [triangle] at h0⟩

end Coelestis.VibrationRotation.Test
