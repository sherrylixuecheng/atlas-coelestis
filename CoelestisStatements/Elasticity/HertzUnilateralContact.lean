import CoelestisStatements.Elasticity.HertzBoussinesqExterior
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EA-22 · Unilateral Hertz contact under the parabolic half-space model

The effective radius, modulus and load are positive. The model uses the parabolic undeformed
separation and the Boussinesq surface Green law. For the Hertz radius and peak pressure, the
pressure is compressive, the deformed gap is zero throughout the contact disk and strictly
positive outside it, pressure and gap are complementary, and the pressure carries the load.

Represent the Euclidean surface by the complex plane. Rotations preserve Lebesgue measure,
the radial pressure and the kernel's distance, reducing each field point to the positive real
axis. The existing interior, rim and exterior evaluations then give the gap conditions.
This verifies existence for the classical ansatz. Uniqueness among unrestricted pressures,
derivation of the half-space Green law and exact spherical geometry are separate problems.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

/-- Surface potential on the Euclidean plane from a semi-ellipsoidal disk pressure. -/
noncomputable def hertzSurfacePotential (p₀ a : ℝ) (x : ℂ) : ℝ :=
  ∫ q : ℂ, p₀ * √(1 - ‖q‖ ^ 2 / a ^ 2) / ‖q - x‖

/-- Deformed gap at the Hertz parameters for the effective paraboloid and half-space. -/
noncomputable def hertzParabolicGap (F R E : ℝ) (x : ℂ) : ℝ :=
  E⁻¹ / π * hertzSurfacePotential (maxPressure F R E) (contactRadius F R E) x -
    (approach F R E - ‖x‖ ^ 2 / (2 * R))

/-- The potential at an arbitrary planar field point agrees with the radial disk integral. -/
theorem hertz_surfacePotential_eq_radial (p₀ : ℝ) {a : ℝ} (ha : 0 < a) (x : ℂ) :
    hertzSurfacePotential p₀ a x = hertzRadialPotential p₀ a ‖x‖ := by
  sorry

/-- A load-controlled unilateral solution for positive Hertz parameters. The gap vanishes
exactly on the closed contact disk, and the pressure and gap have zero product everywhere. -/
theorem hertz_parabolic_unilateral_solution {F R E : ℝ} (hF : 0 < F) (hR : 0 < R) (hE : 0 < E) :
    let a := contactRadius F R E
    let p (x : ℂ) := hertzPressure (maxPressure F R E) a (x.re, x.im)
    (∫ x : ℂ, p x) = F ∧
      ∀ x : ℂ, 0 ≤ p x ∧ 0 ≤ hertzParabolicGap F R E x ∧
        p x * hertzParabolicGap F R E x = 0 ∧
        (hertzParabolicGap F R E x = 0 ↔ ‖x‖ ≤ a) := by
  sorry

end Coelestis.Elasticity
