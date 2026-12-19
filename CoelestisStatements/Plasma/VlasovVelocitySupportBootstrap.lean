import CoelestisStatements.Plasma.VlasovCoulombFieldBound
import CoelestisStatements.Plasma.VlasovCharacteristicSupport

/-!
# PL-15 · Short-time self-consistent velocity support for Vlasov–Poisson

A nonnegative phase-space slice bounded by M with velocities inside the
radius S has spatial density at most (4π/3)MS³. Translate the Coulomb
estimate to an arbitrary field point and choose the spatial cutoff 1/S.
This bounds the acceleration by a constant times S². For a supplied
classical characteristic family with a continuous attained maximal
speed covering the support, a first-crossing argument then bounds that
speed on an explicit short time interval. No existence theorem or
long-time control of arbitrary classical solutions is assumed or proved.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set Filter

/-- The repulsive Coulomb convolution centered at the evaluation point. -/
noncomputable def vlasovUnnormalizedForce (ρ : VlasovVelocity3 → ℝ)
    (x : VlasovVelocity3) : VlasovVelocity3 :=
  -∫ y, ρ (x + y) • vlasovCoulombKernel y

/-- Velocity support and phase-space height control the spatial density. -/
theorem vlasov_density_bounded_by_velocity_ball (f : VlasovVelocity3 → ℝ)
    (M S : ℝ) (hS : 0 < S) (hfM : ∀ v, f v ≤ M) (hf : Integrable f)
    (hSupport : ∀ v, S ≤ ‖v‖ → f v = 0) :
    (∫ v, f v) ≤ (4 * Real.pi / 3) * M * S ^ 3 := by
  sorry

/-- A force bound uniform in the spatial evaluation point. -/
theorem vlasov_force_bounded_by_velocity_ball (f : VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (M B S : ℝ) (hM : 0 ≤ M) (hS : 0 < S)
    (hf0 : ∀ x v, 0 ≤ f x v) (hfM : ∀ x v, f x v ≤ M)
    (hf : ∀ x, Integrable (f x))
    (hSupport : ∀ x v, S ≤ ‖v‖ → f x v = 0)
    (hρ : Integrable (fun x => ∫ v, f x v))
    (hMass : (∫ x, ∫ v, f x v) ≤ B) (x : VlasovVelocity3) :
    ‖vlasovUnnormalizedForce (fun y => ∫ v, f y v) x‖ ≤
      ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 := by
  sorry

/-- The force bound closes a short-time bootstrap for a classical characteristic family. -/
theorem vlasov_velocity_support_short_time {Z : Type*}
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ)
    (position velocity : Z → ℝ → VlasovVelocity3) (speed : ℝ → ℝ)
    (M B S T : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hS : 0 < S) (hT : 0 ≤ T)
    (hSmall : ((4 * Real.pi / 3) * (4 * Real.pi) * M + B) * S ^ 2 * T <
      S - speed 0)
    (hContinuous : Continuous speed)
    (hMax : ∀ t ∈ Icc 0 T, (∀ z, ‖velocity z t‖ ≤ speed t) ∧
      ∃ z, ‖velocity z t‖ = speed t)
    (hf0 : ∀ t ∈ Icc 0 T, ∀ x v, 0 ≤ f t x v)
    (hfM : ∀ t ∈ Icc 0 T, ∀ x v, f t x v ≤ M)
    (hf : ∀ t ∈ Icc 0 T, ∀ x, Integrable (f t x))
    (hSupport : ∀ t ∈ Icc 0 T, ∀ x v, speed t < ‖v‖ → f t x v = 0)
    (hρ : ∀ t ∈ Icc 0 T, Integrable (fun x => ∫ v, f t x v))
    (hMass : ∀ t ∈ Icc 0 T, (∫ x, ∫ v, f t x v) ≤ B)
    (hFlow : ∀ t ∈ Icc 0 T, ∀ z, HasDerivAt (velocity z)
      (vlasovUnnormalizedForce (fun x => ∫ v, f t x v) (position z t)) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    speed t < S := by
  sorry

end Coelestis.Plasma
