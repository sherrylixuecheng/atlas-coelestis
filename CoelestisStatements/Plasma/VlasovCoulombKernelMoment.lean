import Mathlib

/-!
# PL-15 · Three-dimensional Coulomb kernel and velocity moment splitting

The inverse-square kernel is integrable on a three-dimensional ball:
polar coordinates give the exact integral 4πR. Independently, split a
nonnegative velocity profile into a ball and its complement. A pointwise
phase-space bound controls the interior mass and a positive velocity
moment controls the tail. Both estimates are for a fixed phase-space
slice and make no time-propagation or global-existence claim.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Metric MeasureTheory Set Filter

abbrev VlasovVelocity3 := EuclideanSpace ℝ (Fin 3)

/-- Exact local integrability of the Coulomb kernel norm in three dimensions. -/
theorem vlasov_coulomb_kernel_ball (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun v : VlasovVelocity3 => (‖v‖ ^ 2)⁻¹) (ball 0 R) ∧
      (∫ v : VlasovVelocity3 in ball 0 R, (‖v‖ ^ 2)⁻¹) = 4 * Real.pi * R := by
  sorry

/-- Pointwise spatial density bound for a phase-space slice with bounded height and a finite moment. -/
theorem vlasov_density_velocity_split (f : VlasovVelocity3 → ℝ) (R M : ℝ) (m : ℕ)
    (hR : 0 < R) (hM : 0 ≤ M) (hf0 : ∀ v, 0 ≤ f v) (hfM : ∀ v, f v ≤ M)
    (hf : Integrable f) (hm : Integrable (fun v => ‖v‖ ^ m * f v)) :
    (∫ v, f v) ≤ (4 * Real.pi / 3) * M * R ^ 3 +
      (∫ v, ‖v‖ ^ m * f v) / R ^ m := by
  sorry

end Coelestis.Plasma
