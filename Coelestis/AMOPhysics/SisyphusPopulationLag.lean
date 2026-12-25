import Coelestis.AMOPhysics.SisyphusPhaseAverage
import Mathlib

/-!
# AM-23 · Population lag and mean force in the reduced rate model

The prescribed optical pumping rates are Γs(1 ± cos θ)/9.
Their sum is the inverse of the pumping time, and their difference
sets the local equilibrium polarization to cos θ. At velocity v,
the phase advances at rate 2kv. Solving the stationary transport
equation for the polarization and averaging the resulting force gives
the exact reduced-model mean force, including its low-velocity slope.
The rates and state-dependent optical potentials are inputs here.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

noncomputable def sisyphusStationaryPolarization (a θ : ℝ) : ℝ :=
  (Real.cos θ + a * Real.sin θ) / (1 + a ^ 2)

noncomputable def sisyphusPolarizedForce (ℏ k d s a θ : ℝ) : ℝ :=
  -(2 / 3) * ℏ * k * d * s * Real.sin θ * sisyphusStationaryPolarization a θ

theorem sisyphus_stationary_population_lag (a θ : ℝ) :
    HasDerivAt (sisyphusStationaryPolarization a)
      ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) θ ∧
    a * ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) =
      Real.cos θ - sisyphusStationaryPolarization a θ ∧
    |sisyphusStationaryPolarization a θ| ≤ 1 := by
  have hDen : 0 < 1 + a ^ 2 := by positivity
  refine ⟨((Real.hasDerivAt_cos θ).add
    ((Real.hasDerivAt_sin θ).const_mul a)).div_const _, ?_, ?_⟩
  · unfold sisyphusStationaryPolarization
    field_simp [hDen.ne'] <;> ring
  · unfold sisyphusStationaryPolarization
    rw [abs_div, abs_of_pos hDen, div_le_one hDen]
    have h₁ := Real.sin_sq_add_cos_sq θ
    have h₂ := sq_nonneg (a * Real.cos θ - Real.sin θ)
    have h₃ := sq_nonneg (Real.cos θ + a * Real.sin θ)
    have h₄ := mul_nonneg (sq_nonneg a) (sq_nonneg a)
    have hbound : (Real.cos θ + a * Real.sin θ) ^ 2 ≤ (1 + a ^ 2) ^ 2 := by
      have hsum : (Real.cos θ + a * Real.sin θ) ^ 2 +
          (a * Real.cos θ - Real.sin θ) ^ 2 = 1 + a ^ 2 := by
        linear_combination (1 + a ^ 2) * h₁
      nlinarith only [h₂, h₄, hsum, sq_nonneg a]
    exact (sq_le_sq₀ (abs_nonneg _) hDen.le).mp (by simpa only [sq_abs] using hbound)

theorem sisyphus_stationary_mean_force (ℏ k d s a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, sisyphusPolarizedForce ℏ k d s a θ) / Real.pi =
      -(1 / 3) * ℏ * k * d * s * a / (1 + a ^ 2) := by
  have hsin := sisyphus_continuous_phase_moments.1
  have hsinCos : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ) = 0 := by
    let F (θ : ℝ) := Real.sin θ ^ 2 / 2
    have hd (θ : ℝ) : HasDerivAt F (Real.sin θ * Real.cos θ) θ := by
      convert (((Real.hasDerivAt_sin θ).pow 2).div_const 2) using 1
      ring
    have hc : Continuous (fun θ : ℝ => Real.sin θ * Real.cos θ) :=
      Real.continuous_sin.mul Real.continuous_cos
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (hc.intervalIntegrable _ _)]
    simp [F]
  have hIntegrand (θ : ℝ) :
      sisyphusPolarizedForce ℏ k d s a θ =
        (-(2 / 3) * ℏ * k * d * s / (1 + a ^ 2)) *
          (Real.sin θ * Real.cos θ + a * Real.sin θ ^ 2) := by
    unfold sisyphusPolarizedForce sisyphusStationaryPolarization
    have hden : (1 + a ^ 2) ≠ 0 := by positivity
    field_simp [hden] <;> ring
  simp_rw [hIntegrand]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_const_mul, hsinCos, hsin]
    field_simp [Real.pi_ne_zero] <;> ring
  · exact (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  · exact (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _

theorem sisyphus_stationary_mean_force_slope (ℏ k d Γ s : ℝ)
    (hΓ : 0 < Γ) (hs : 0 < s) :
    HasDerivAt
      (fun v => (∫ θ in (0 : ℝ)..Real.pi,
        sisyphusPolarizedForce ℏ k d s (2 * k * v * sisyphusPumpingTime Γ s) θ) / Real.pi)
      (-sisyphusFriction ℏ k d Γ s) 0 := by
  let C := 2 * k * sisyphusPumpingTime Γ s
  let K := -(1 / 3) * ℏ * k * d * s
  have hC : HasDerivAt (fun v : ℝ => C * v) C 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul C
  have hD : HasDerivAt (fun v : ℝ => 1 + (C * v) ^ 2) 0 0 := by
    simpa using (hC.pow 2).const_add 1
  have hRat : HasDerivAt (fun v : ℝ => K * (C * v) / (1 + (C * v) ^ 2)) (K * C) 0 := by
    simpa using (hC.const_mul K).fun_div hD (by simp)
  have hSlope : K * C = -sisyphusFriction ℏ k d Γ s := by
    rw [(sisyphus_friction_diffusion ℏ k d Γ s hΓ hs).1]
    dsimp [K, C, sisyphusPumpingTime]
    field_simp [hΓ.ne', hs.ne'] <;> ring
  rw [hSlope] at hRat
  convert hRat using 1
  funext v
  rw [sisyphus_stationary_mean_force]
  congr 2 <;> dsimp [C, K] <;> ring

end Coelestis.AMOPhysics

/-! ## AM-39 · Sisyphus friction from the population-lag mean force (AM-48.4, AM-48.5)

Appended 2026-12-25 from the standalone AM-39 draft (import cycle: AM-39's module is upstream of
this one). AM-39 (`AMOPhysics.SisyphusCoolingBalance`) supplies the lin ⊥ lin friction coefficient
`sisyphusFriction` as a formula; here it is the negative zero-velocity slope of the phase-averaged
mean force of this reduced rate model (AM-48.3), and the AM-39 balance energy `ℏ d s / 4` and
sub-Doppler criterion `d s < 2 Γ` follow with the friction taken from that slope. The
force-fluctuation diffusion `sisyphusDiffusion` stays a supplied coefficient. Written by Claude
Opus 5.5 medium. -/
namespace Coelestis.AMOPhysics

/-- Phase-averaged force of the reduced Sisyphus rate model at velocity `v` (AM-48). -/
noncomputable def am39MeanForce (ℏ k d Γ s v : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi,
    sisyphusPolarizedForce ℏ k d s (2 * k * v * sisyphusPumpingTime Γ s) θ) / Real.pi

/-- The friction coefficient is the negative zero-velocity slope of the mean force. -/
theorem am39_friction_eq_neg_slope (ℏ k d Γ s : ℝ) (hΓ : 0 < Γ) (hs : 0 < s) :
    -deriv (am39MeanForce ℏ k d Γ s) 0 = 3 * ℏ * k ^ 2 * d / Γ := by
  have hSlope : HasDerivAt (am39MeanForce ℏ k d Γ s) (-sisyphusFriction ℏ k d Γ s) 0 :=
    sisyphus_stationary_mean_force_slope ℏ k d Γ s hΓ hs
  rw [hSlope.deriv, neg_neg, (sisyphus_friction_diffusion ℏ k d Γ s hΓ hs).1]

/-- Balance energy and sub-Doppler criterion with the friction taken from the mean-force slope. -/
theorem am39_balance_from_mean_force (ℏ k d Γ s : ℝ)
    (hℏ : 0 < ℏ) (hk : 0 < k) (hd : 0 < d) (hΓ : 0 < Γ) (hs : 0 < s) :
    sisyphusDiffusion ℏ k d Γ s / (-deriv (am39MeanForce ℏ k d Γ s) 0) = ℏ * (d * s / 4) ∧
    (sisyphusDiffusion ℏ k d Γ s / (-deriv (am39MeanForce ℏ k d Γ s) 0) < ℏ * (Γ / 2) ↔
      d * s < 2 * Γ) := by
  have hSlope : HasDerivAt (am39MeanForce ℏ k d Γ s) (-sisyphusFriction ℏ k d Γ s) 0 :=
    sisyphus_stationary_mean_force_slope ℏ k d Γ s hΓ hs
  rw [hSlope.deriv, neg_neg]
  exact sisyphus_balance_below_doppler ℏ k d Γ s hℏ hk hd hΓ hs

end Coelestis.AMOPhysics
