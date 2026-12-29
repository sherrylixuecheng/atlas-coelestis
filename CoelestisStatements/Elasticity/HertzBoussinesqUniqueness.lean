import CoelestisStatements.Elasticity.HertzUnilateralContact
import CoelestisStatements.Elasticity.HertzContactPressureUniqueness
import CoelestisStatements.Elasticity.HertzPlanarCoulombWork

/-!
# EA-22 · Selection of the Hertz pressure by unilateral Boussinesq contact

At positive load, effective curvature radius and modulus, consider a nonnegative, continuous,
bounded and integrable pressure on the entire Euclidean plane, with arbitrary scalar approach.
Use the parabolic undeformed gap and the Boussinesq surface response. If the pressure carries
the load, the gap is nonnegative, and pressure and gap are complementary everywhere, then the
pressure is the semi-ellipsoidal Hertz profile and the approach is the Hertz approach.

For the difference of two pressures, Fubini identifies the integrated pressure-response
work with the positive compliance times the planar Coulomb quadratic form. Strict positivity
and equal-load complementarity identify the pressures. The centre is under positive pressure,
so the equality of displacements there also identifies the approaches.
The uniqueness class in particular includes continuous compactly supported pressures. The
three-dimensional derivation of the Boussinesq Green law and exact spherical gaps are outside
this parabolic surface model.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set Filter ContinuumMechanics.Contact

namespace Coelestis.Elasticity

/-- Boussinesq displacement for a general pressure on the Euclidean surface. -/
noncomputable def hertzBoussinesqResponse (E : ℝ) (p : ℂ → ℝ) (x : ℂ) : ℝ :=
  E⁻¹ / π * ∫ y : ℂ, p y * ‖y - x‖⁻¹

/-- The compressive contact solution and its approach are forced by the parabolic geometry,
Boussinesq displacement, complementarity and load balance. -/
theorem hertz_pressure_and_approach_unique {F R E δ : ℝ} {p : ℂ → ℝ}
    (hF : 0 < F) (hR : 0 < R) (hE : 0 < E)
    (hp : Continuous p) (hInt : Integrable p) {M : ℝ} (hM : 0 ≤ M)
    (hBounds : ∀ x, 0 ≤ p x ∧ p x ≤ M) (hLoad : (∫ x : ℂ, p x) = F)
    (hContact : ∀ x : ℂ, let g := hertzBoussinesqResponse E p x - (δ - ‖x‖ ^ 2 / (2 * R))
      0 ≤ g ∧ p x * g = 0) :
    p = (fun x : ℂ => hertzPressure (maxPressure F R E) (contactRadius F R E) (x.re, x.im)) ∧
      δ = approach F R E := by
  sorry

end Coelestis.Elasticity
