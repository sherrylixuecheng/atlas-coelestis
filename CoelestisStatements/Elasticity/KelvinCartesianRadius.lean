import Mathlib

/-!
# EA-21 · Cartesian derivatives of the reciprocal radius

Translate a three-dimensional point along each Cartesian basis direction.
Where the squared radius is positive, differentiate the reciprocal square
root on two successive coordinate slices. Its mixed derivative is the
radial scalar Hessian used in the Kelvin Navier residual calculation.
The Kelvin tensor product terms and the distributional force at the
origin are outside this module.
-/

set_option autoImplicit false
namespace Coelestis.Elasticity

open Filter
open scoped BigOperators Topology

/-- Translate in the j-th Cartesian direction. -/
def kelvinTranslate (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  x i + t * (if i = j then 1 else 0)

/-- The inverse distance to the source point. -/
noncomputable def kelvinInvRadius (x : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (∑ i, x i ^ 2))⁻¹

/-- First Cartesian derivative off the pole. -/
theorem kelvin_invRadius_partial (x : Fin 3 → ℝ) (j : Fin 3)
    (hx : 0 < ∑ i, x i ^ 2) :
    HasDerivAt (fun t => kelvinInvRadius (kelvinTranslate x j t))
      (-x j * kelvinInvRadius x ^ 3) 0 := by
  sorry

/-- The mixed second Cartesian derivative is the radial Hessian away from the source. -/
theorem kelvin_invRadius_mixed_partial (x : Fin 3 → ℝ) (j k : Fin 3)
    (hx : 0 < ∑ i, x i ^ 2) :
    HasDerivAt
      (fun t => deriv (fun s => kelvinInvRadius
        (kelvinTranslate (kelvinTranslate x k t) j s)) 0)
      (3 * x j * x k * kelvinInvRadius x ^ 5 -
        (if j = k then 1 else 0) * kelvinInvRadius x ^ 3) 0 := by
  sorry

end Coelestis.Elasticity
