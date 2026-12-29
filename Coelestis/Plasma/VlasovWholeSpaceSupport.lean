import Coelestis.Plasma.VlasovCoulombFieldLp
import Coelestis.Plasma.VlasovCharacteristicSupport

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
  intro s hs x
  obtain ⟨hMassIntegrable, hMassBound⟩ := hMass s hs
  obtain ⟨hMomentIntegrable, hMomentBound⟩ := hMoment s hs
  let ρ : VlasovVelocity3 → ℝ := fun y => ∫ v, f s y v
  let j : VlasovVelocity3 → ℝ := fun y => ∫ v, ‖v‖ ^ m * f s y v
  let p := ((m : ℝ) + 3) / 3
  let q := Real.conjExponent p
  let A := (4 * Real.pi / 3) * M
  let C := (2 * A) ^ p / A
  obtain ⟨hFieldIntegrable, hFieldBound⟩ := vlasov_coulomb_field_of_velocity_moment
    (f s) M m hM hm (hDensity s hs) hMassIntegrable hMomentIntegrable x
  change ‖vlasovCoulombFieldOfDensity ρ x‖ ≤
    (C * ∫ y, j y) ^ (1 / p) * (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) + ∫ y, ρ y at hFieldBound
  have hMassMarginal : (∫ y, ρ y) ≤ B := by
    rw [integral_prod _ hMassIntegrable] at hMassBound
    exact hMassBound
  have hMomentMarginal : (∫ y, j y) ≤ J := by
    rw [integral_prod _ hMomentIntegrable] at hMomentBound
    exact hMomentBound
  have hp : 0 < p := by dsimp [p]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hj : 0 ≤ ∫ y, j y :=
    integral_nonneg fun y => integral_nonneg fun v =>
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (hDensity s hs y v).1
  have hPower : (C * ∫ y, j y) ^ (1 / p) ≤ (C * J) ^ (1 / p) :=
    Real.rpow_le_rpow (mul_nonneg hC hj) (mul_le_mul_of_nonneg_left hMomentMarginal hC)
      (one_div_nonneg.mpr hp.le)
  have hCoefficient : 0 ≤ (4 * Real.pi / (3 - 2 * q)) ^ (1 / q) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by
      have hmReal : (6 : ℝ) < m := by exact_mod_cast hm
      have hpThree : 3 < p := by dsimp [p]; linarith
      have hq : q < 3 / 2 := (div_lt_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
      linarith)) _
  exact ⟨hFieldIntegrable,
    hFieldBound.trans (add_le_add (mul_le_mul_of_nonneg_right hPower hCoefficient) hMassMarginal)⟩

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
  intro a s hs
  let K := vlasovWholeSpaceFieldEnvelope M B J m
  let acc (u : ℝ) := vlasovCoulombFieldOfDensity (fun y => ∫ v, f u y v) (X a u)
  have hField := vlasov_whole_space_uniform_field f M B J T m hM hm hDensity hMass hMoment
  have hChange : ‖V a s - V a 0‖ ≤ K * s :=
    vlasov_velocity_displacement (V a) acc K s hs.1
      (fun u hu => (hCharacteristic a u ⟨hu.1, hu.2.trans hs.2⟩).2)
      (fun u hu => (hField u ⟨hu.1, hu.2.le.trans hs.2⟩ (X a u)).2)
  calc
    ‖V a s‖ = ‖V a s - V a 0 + V a 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖V a s - V a 0‖ + ‖V a 0‖ := norm_add_le _ _
    _ ≤ R + K * s := by linarith [hInitial a]

end Coelestis.Plasma
