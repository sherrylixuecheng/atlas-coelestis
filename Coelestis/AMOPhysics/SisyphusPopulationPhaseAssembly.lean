import Coelestis.AMOPhysics.SisyphusPopulationLag
import Coelestis.AMOPhysics.SisyphusPhaseAverage
import Mathlib

/-! The prescribed reduced population-lag and uniform phase-average result for
AM-24. Recoil is excluded by this reduced statement. -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.AMOPhysics

theorem sisyphus_population_phase_average_scope_closed
    (ℏ k d Γ s : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : d < 0)
    (hΓ : 0 < Γ) (hs : 0 < s) :
    ((∫ x in (0 : ℝ)..Real.pi,
      ((4 / 3) * ℏ * k ^ 2 * d * s * sisyphusPumpingTime Γ s) * (Real.sin x) ^ 2) /
      Real.pi = sisyphusFriction ℏ k d Γ s) ∧
    ((∫ x in (0 : ℝ)..Real.pi,
      (2 * ℏ ^ 2 * k ^ 2 * d ^ 2 / Γ * s) * (Real.sin x) ^ 4) /
      Real.pi = sisyphusDiffusion ℏ k d Γ s) ∧
    ((∀ a θ : ℝ,
      a * ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) =
        Real.cos θ - sisyphusStationaryPolarization a θ ∧
      |sisyphusStationaryPolarization a θ| ≤ 1) ∧
      (∫ θ in (0 : ℝ)..Real.pi,
        sisyphusPolarizedForce ℏ k d s 0 θ) / Real.pi = 0) := by
  obtain ⟨hCoeff₁, hCoeff₂⟩ :=
    sisyphus_continuous_phase_coefficients ℏ k d Γ s hΓ hs
  refine ⟨hCoeff₁, hCoeff₂, ?_⟩
  constructor
  · intro a θ
    exact (sisyphus_stationary_population_lag a θ).2
  · rw [sisyphus_stationary_mean_force]
    ring

end Coelestis.AMOPhysics
