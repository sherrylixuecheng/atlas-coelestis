import Coelestis.GeneralRelativity.SphericalPositiveMass

/-!
# Tests for positive mass in a spherical areal coordinate

The flat profile realizes every hypothesis at zero mass. On a Schwarzschild
exterior sphere, the same Hawking-mass formula recovers the lapse parameter.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

private theorem flat_mass : arealHawkingMass (fun _ => 1) = fun _ => 0 := by
  funext r
  simp [arealHawkingMass]

/-- The flat profile satisfies the curvature, centre and mass-limit hypotheses together, and the
theorem returns zero mass, bounded Hawking masses and the rigidity clause. -/
example : 0 ≤ (0 : ℝ) ∧
    (∀ r ≥ 0, 0 ≤ arealHawkingMass (fun _ => 1) r ∧ arealHawkingMass (fun _ => 1) r ≤ 0) ∧
    ((0 : ℝ) = 0 ↔ ∀ r > 0, (fun _ : ℝ => (1 : ℝ)) r = 1) :=
  arealHawkingMass_bounds_and_rigidity (f' := fun _ => 0) continuousWithinAt_const
    (fun r _ => hasDerivAt_const r 1) (fun r _ => by simp [arealScalarCurvature])
    (by rw [flat_mass]; exact tendsto_const_nhds)

/-- Known answer: the Schwarzschild exterior with `M = 1` is scalar-flat at `r = 2`. -/
example : arealScalarCurvature (fun s => 1 - 2 * 1 / s) (fun s => 2 * 1 / s ^ 2) 2 = 0 := by
  norm_num [arealScalarCurvature]

/-- The Schwarzschild lapse yields its parameter as the Hawking mass away from the centre. -/
example (M r : ℝ) (hr : 0 < r) :
    arealHawkingMass (fun s => 1 - 2 * M / s) r = M := by
  unfold arealHawkingMass
  field_simp [ne_of_gt hr]
  ring

end CoelestisTest.GeneralRelativity
