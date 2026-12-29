import CoelestisStatements.Plasma.VlasovCoulombFarField
import CoelestisStatements.Plasma.VlasovSpatialMomentInterpolation

/-!
# PL-111 · Whole-space Coulomb field from an integrable density in Lᵖ

For a signed density with finite absolute mass and real exponent p > 3,
Hölder on a near ball uses the exact q-power integral of the inverse-square
kernel. Outside the ball, the inverse-square bound uses only absolute mass.
Translation and reflection give absolute convergence and a uniform bound
at every center for the actual unnormalized Coulomb integral.

For a nonnegative bounded phase-space profile, a finite velocity moment of
integer order m > 6 gives p = (m+3)/3 for its spatial density. These are
fixed-time estimates. Kinetic time propagation and global existence
require further results. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- The exact q-power integral of the Coulomb kernel norm on a three-dimensional ball. -/
theorem vlasov_coulomb_kernel_ball_rpow (R q : ℝ) (hR : 0 < R) (hq : q < 3 / 2) :
    IntegrableOn (fun v : VlasovVelocity3 => ‖vlasovCoulombKernel v‖ ^ q) (ball 0 R) ∧
      (∫ v : VlasovVelocity3 in ball 0 R, ‖vlasovCoulombKernel v‖ ^ q) =
        4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q)) := by
  sorry

/-- Finite absolute mass and a spatial Lᵖ norm, p > 3, bound the actual Coulomb field everywhere. -/
theorem vlasov_coulomb_field_lp (ρ : VlasovVelocity3 → ℝ) (x : VlasovVelocity3) (p R : ℝ)
    (hp : 3 < p) (hR : 0 < R) (hMass : Integrable ρ) (hLp : MemLp ρ (ENNReal.ofReal p)) :
    let q := Real.conjExponent p
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
      ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
        (∫ y, ‖ρ y‖ ^ p) ^ (1 / p) *
          (4 * Real.pi * (R ^ (3 - 2 * q) / (3 - 2 * q))) ^ (1 / q) +
        (∫ y, ‖ρ y‖) / R ^ 2 := by
  sorry

/-- A bounded phase-space slice with finite mass and a velocity moment m > 6 yields a bounded force. -/
theorem vlasov_coulomb_field_of_velocity_moment
    (f : VlasovVelocity3 → VlasovVelocity3 → ℝ) (M : ℝ) (m : ℕ)
    (hM : 0 < M) (hm : 6 < m) (hf : ∀ x v, 0 ≤ f x v ∧ f x v ≤ M)
    (hMass : Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => f z.1 z.2)
      (volume.prod volume))
    (hMoment : Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => ‖z.2‖ ^ m * f z.1 z.2)
      (volume.prod volume)) (x : VlasovVelocity3) :
    let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f y v
    let J : VlasovVelocity3 → ℝ := fun y => ∫ v, ‖v‖ ^ m * f y v
    let p := ((m : ℝ) + 3) / 3
    let q := Real.conjExponent p
    let A := (4 * Real.pi / 3) * M
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
      ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
        (((2 * A) ^ p / A) * (∫ y, J y)) ^ (1 / p) *
          (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) + ∫ y, ρ y := by
  sorry

end Coelestis.Plasma
