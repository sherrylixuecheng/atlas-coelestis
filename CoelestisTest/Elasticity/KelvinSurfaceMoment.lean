import Coelestis.Elasticity.KelvinSurfaceMoment

/-!
# EA-21 · Tests for Euclidean surface moments and the Kelvin resultant

* Known answers: on the unit sphere with Mathlib's polar surface measure the cross moment
  `∫ n₀ n₁` vanishes and the diagonal moment `∫ n₁²` is `4π/3`.
* Non-vacuity of the resultant: shear modulus 1, Poisson ratio 1/4 with the matching Lamé
  constant 1, radius 2 and point force `(0, 0, 5)`; the traction integrated over the sphere
  of radius 2 balances the force component `-5`.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Metric

example : (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.val 0 * n.val 1
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0 := by
  simpa using kelvin_surface_second_moment 0 1

example : (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, n.val 1 * n.val 1
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 4 * Real.pi / 3 := by
  simpa using kelvin_surface_second_moment 1 1

/-- The resultant theorem applies with `μ = 1`, `ν = 1/4`, `λ = 1` (so `(1 - 2ν) λ = 2 μ ν`),
radius 2 and force `(0, 0, 5)`. -/
example : (2 : ℝ) ^ 2 * (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      kelvinSphereTraction 1 1 (1 / 4) 2 ![0, 0, 5] (fun j => n.val j) 2
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = -(![0, 0, 5] : Fin 3 → ℝ) 2 :=
  kelvin_surface_traction_resultant 1 1 (1 / 4) 2 ![0, 0, 5] one_pos (by norm_num) two_pos
    (by norm_num) 2

end Coelestis.Elasticity
