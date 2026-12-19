import Coelestis.Elasticity.KelvinPointForce

/-! EA-21 · Tests for the Kelvin point-force assembly.

* Known answers: the Kelvin displacement of a unit axial force at the unit
  axial point with μ = 1, ν = 0 is 1/(4π); the axial traction on the unit
  sphere at the pole of the force is −1/(2π) for μ = 1, λ = ν = 0.
* Non-vacuity: the headline hypotheses hold together for a physical solid
  (μ = 1, ν = 1/4, λ = 1, i.e. λ = μ), and the headline then gives the Navier
  identity at an off-pole point and the resultant −F on a sphere.
-/

set_option autoImplicit false
open MeasureTheory Metric

namespace Coelestis.Elasticity

/-- Known answer: u₀(e₀) = (3 + 1)/(16π) = 1/(4π) for F = e₀, μ = 1, ν = 0. -/
example : kelvinDisplacement 1 0 ![1, 0, 0] ![1, 0, 0] 0 = 1 / (4 * Real.pi) := by
  have hr : kelvinInvRadius ![1, 0, 0] = 1 := by
    simp [kelvinInvRadius, Fin.sum_univ_three]
  rw [kelvinDisplacement, hr]
  simp only [Fin.sum_univ_three]
  field_simp
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Known answer: the axial traction at the pole of the force on the unit sphere. -/
example : kelvinSphereTraction 1 0 0 1 ![1, 0, 0] ![1, 0, 0] 0 = -1 / (2 * Real.pi) := by
  rw [kelvin_point_force_traction 1 0 0 1 _ _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Fin.sum_univ_three])]
  norm_num [dotProduct, Fin.sum_univ_three]
  field_simp
  ring

/-- Non-vacuity: the hypotheses of `kelvin_point_force` hold for μ = 1, ν = 1/4, λ = 1. -/
example : 0 < (1 : ℝ) ∧ (1 / 4 : ℝ) < 1 / 2 ∧ (1 - 2 * (1 / 4 : ℝ)) * 1 = 2 * 1 * (1 / 4) := by
  norm_num

/-- The headline for this solid: Navier at the off-pole point e₀ and resultant −F on
the sphere of radius 2, for the transverse force F = e₁. -/
example :
    (1 - 2 * (1 / 4 : ℝ)) *
        (∑ j, kelvinPartial (kelvinPartial
          (fun y => kelvinDisplacement 1 (1 / 4) ![0, 1, 0] y 1) j) j ![1, 0, 0]) +
      (∑ j, kelvinPartial (kelvinPartial
          (fun y => kelvinDisplacement 1 (1 / 4) ![0, 1, 0] y j) j) 1 ![1, 0, 0]) = 0 ∧
    (2 : ℝ)^2 * (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        kelvinSphereTraction 1 1 (1 / 4) 2 ![0, 1, 0] (fun j => n.val j) 1
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = -1 := by
  have h := kelvin_point_force 1 1 (1 / 4) ![0, 1, 0] (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.1 ![1, 0, 0] (by norm_num [Fin.sum_univ_three]) 1, ?_⟩
  simpa using h.2 2 (by norm_num) 1

end Coelestis.Elasticity
