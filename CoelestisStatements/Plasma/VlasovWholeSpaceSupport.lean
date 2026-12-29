import CoelestisStatements.Plasma.VlasovCoulombFieldLp
import CoelestisStatements.Plasma.VlasovCharacteristicSupport

/-!
# PL-113 · Whole-space Coulomb characteristics with a uniform velocity moment

Consider nonnegative phase-space densities with a common pointwise height,
mass bound and finite velocity moment of integer order m > 6 on [0,T].
The fixed-time moment estimate and Fubini give a single bound on the
unnormalized Coulomb field, with absolute convergence at each point.
A differentiable characteristic with this self-consistent acceleration
and bounded initial velocity remains in an explicitly growing velocity ball.
The density bounds and the characteristic family are given. Existence of
the flow and propagation of the assumed moment bound remain separate
questions. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set

/-- A uniform acceleration bound at the unit Coulomb splitting radius. -/
noncomputable def vlasovWholeSpaceFieldEnvelope (M B J : ℝ) (m : ℕ) : ℝ :=
  let p := ((m : ℝ) + 3) / 3
  let q := Real.conjExponent p
  let A := (4 * Real.pi / 3) * M
  ((((2 * A) ^ p / A) * J) ^ (1 / p)) *
    (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) + B

/-- Uniform mass, phase-space height and moment bounds control the actual Coulomb field. -/
theorem vlasov_whole_space_uniform_field
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ) (M B J T : ℝ) (m : ℕ)
    (hM : 0 < M) (hm : 6 < m)
    (hDensity : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ f s x v ∧ f s x v ≤ M)
    (hMass : ∀ s ∈ Icc 0 T,
      Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => f s z.1 z.2) (volume.prod volume) ∧
      (∫ z : VlasovVelocity3 × VlasovVelocity3, f s z.1 z.2 ∂(volume.prod volume)) ≤ B)
    (hMoment : ∀ s ∈ Icc 0 T,
      Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => ‖z.2‖ ^ m * f s z.1 z.2)
        (volume.prod volume) ∧
      (∫ z : VlasovVelocity3 × VlasovVelocity3, ‖z.2‖ ^ m * f s z.1 z.2
        ∂(volume.prod volume)) ≤ J) :
    ∀ s ∈ Icc 0 T, ∀ x : VlasovVelocity3,
      let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f s y v
      Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) ∧
        ‖vlasovCoulombFieldOfDensity ρ x‖ ≤ vlasovWholeSpaceFieldEnvelope M B J m := by
  sorry

/-- Bounded initial velocities stay inside a common velocity ball along the whole-space
Coulomb characteristics, with a radius determined by the mass and moment bounds. -/
theorem vlasov_whole_space_characteristic_support {Z : Type*}
    (f : ℝ → VlasovVelocity3 → VlasovVelocity3 → ℝ) (M B J T R : ℝ) (m : ℕ)
    (hM : 0 < M) (hm : 6 < m)
    (hDensity : ∀ s ∈ Icc 0 T, ∀ x v, 0 ≤ f s x v ∧ f s x v ≤ M)
    (hMass : ∀ s ∈ Icc 0 T,
      Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => f s z.1 z.2) (volume.prod volume) ∧
      (∫ z : VlasovVelocity3 × VlasovVelocity3, f s z.1 z.2 ∂(volume.prod volume)) ≤ B)
    (hMoment : ∀ s ∈ Icc 0 T,
      Integrable (fun z : VlasovVelocity3 × VlasovVelocity3 => ‖z.2‖ ^ m * f s z.1 z.2)
        (volume.prod volume) ∧
      (∫ z : VlasovVelocity3 × VlasovVelocity3, ‖z.2‖ ^ m * f s z.1 z.2
        ∂(volume.prod volume)) ≤ J)
    (X V : Z → ℝ → VlasovVelocity3)
    (hCharacteristic : ∀ a s, s ∈ Icc 0 T →
      HasDerivAt (X a) (V a s) s ∧
      HasDerivAt (V a) (vlasovCoulombFieldOfDensity (fun y => ∫ v, f s y v) (X a s)) s)
    (hInitial : ∀ a, ‖V a 0‖ ≤ R) :
    ∀ a s, s ∈ Icc 0 T → ‖V a s‖ ≤ R + vlasovWholeSpaceFieldEnvelope M B J m * s := by
  sorry

end Coelestis.Plasma
