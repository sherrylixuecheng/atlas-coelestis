import Coelestis.GeneralRelativity.SphericalPositiveMass

/-!
# Tests for positive mass in a spherical areal coordinate

The flat profile realizes every hypothesis at zero mass. On a Schwarzschild
exterior sphere, the same Hawking-mass formula recovers the lapse parameter.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The flat profile satisfies the curvature, centre and mass-limit hypotheses together. -/
example :
    ∃ (f f' : ℝ → ℝ) (M : ℝ), ContinuousWithinAt f (Set.Ici 0) 0 ∧
      (∀ r > 0, HasDerivAt f (f' r) r) ∧
      (∀ r > 0, 0 ≤ arealScalarCurvature f f' r) ∧
      Filter.Tendsto (arealHawkingMass f) Filter.atTop (nhds M) := by
  refine ⟨fun _ => 1, fun _ => 0, 0, continuousWithinAt_const, ?_, ?_, ?_⟩
  · exact fun r _ => hasDerivAt_const r 1
  · simp [arealScalarCurvature]
  · have hFlat : arealHawkingMass (fun _ => 1) = fun _ => 0 := by
      funext r
      simp [arealHawkingMass]
    rw [hFlat]
    exact tendsto_const_nhds

/-- The Schwarzschild lapse yields its parameter as the Hawking mass away from the centre. -/
example (M r : ℝ) (hr : 0 < r) :
    arealHawkingMass (fun s => 1 - 2 * M / s) r = M := by
  unfold arealHawkingMass
  field_simp [ne_of_gt hr]
  ring

end CoelestisTest.GeneralRelativity
