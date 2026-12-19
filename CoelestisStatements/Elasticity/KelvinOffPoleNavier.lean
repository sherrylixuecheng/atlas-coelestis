import CoelestisStatements.Elasticity.KelvinCartesianRadius
import CoelestisStatements.Elasticity.KelvinNavierResidual

/-!
# EA-21 · The Kelvin displacement solves the Navier equation off the pole

Use the Cartesian inverse-radius derivatives and differentiate the
complete point-force tensor, including both products with the spatial
coordinates. The resulting Hessian equals the previously contracted jet.
This proves the classical Navier equation at every nonzero point for the
normalized Kelvin displacement. The distribution at the pole remains
separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.Elasticity

/-- The normalized Cartesian displacement from the Kelvin Green tensor. -/
noncomputable def kelvinDisplacement (μ ν : ℝ) (F x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ((3 - 4 * ν) * F i * kelvinInvRadius x +
      x i * (∑ l, x l * F l) * kelvinInvRadius x ^ 3) /
    (16 * Real.pi * μ * (1 - ν))

/-- Cartesian partial derivative of a scalar field, along a coordinate line. -/
noncomputable def kelvinPartial (f : (Fin 3 → ℝ) → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (kelvinTranslate x j t)) 0

/-- The full Cartesian mixed derivative equals the contracted Kelvin jet. -/
theorem kelvin_displacement_mixed_partial
    (μ ν : ℝ) (F x : Fin 3 → ℝ) (i j k : Fin 3) (hx : 0 < ∑ l, x l ^ 2) :
    kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) k x =
      kelvinHessianJet (3 - 4 * ν) (kelvinInvRadius x) x F i j k /
        (16 * Real.pi * μ * (1 - ν)) := by
  sorry

/-- The actual Cartesian derivatives satisfy the isotropic Navier equation off the pole. -/
theorem kelvin_off_pole_navier (μ ν : ℝ) (F x : Fin 3 → ℝ)
    (hx : 0 < ∑ l, x l ^ 2) (i : Fin 3) :
    (1 - 2 * ν) * (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y i) j) j x) +
      (∑ j, kelvinPartial (kelvinPartial (fun y => kelvinDisplacement μ ν F y j) j) i x) = 0 := by
  sorry

end Coelestis.Elasticity
