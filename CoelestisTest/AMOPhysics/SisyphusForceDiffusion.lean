import Coelestis.AMOPhysics.SisyphusForceDiffusion

/-!
# Tests for AM-39 · Force-fluctuation diffusion from the rate model

1. **Non-vacuity**: `p(t) = Π + (p₀ − Π) e^{−γt}` solves the two-state rate equation for any
   rates with `γ = γ₊ + γ₋ ≠ 0`. With the real amplitudes `a θ = √((1 + cos θ)/2)` and
   `b θ = √((1 − cos θ)/2)`, `Γ = d = 1` and `Ω = √5` (so `κ = 5/5 = 1 = s`), every hypothesis
   of `sisyphus_diffusion_from_rate_model` holds.
2. **Known answer (two-state integral)**: for `γ₊ = γ₋ = 1` and `F± = ±1`,
   `∫₀^∞ C = 2² · (1/2)(1/2)/2 = 1/2`.
3. **Known answer (AM-39)**: with `ℏ = k = d = Γ = s = 1`, the four-phase average of the
   integrated force autocorrelation is `3/4`, the AM-39 value `3 ℏ² k² d² s/(4 Γ)`.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics.AM39DiffusionTest

open MeasureTheory Set Real

/-- The explicit relaxing solution of the two-state rate equation. -/
private noncomputable def relaxSol (γu γd p0 : ℝ) (t : ℝ) : ℝ :=
  γu / (γu + γd) + (p0 - γu / (γu + γd)) * Real.exp (-(γu + γd) * t)

private theorem relaxSol_hasDerivAt (γu γd p0 : ℝ) (hγ : γu + γd ≠ 0) (t : ℝ) :
    HasDerivAt (relaxSol γu γd p0)
      (γu * (1 - relaxSol γu γd p0 t) - γd * relaxSol γu γd p0 t) t := by
  have h := (((hasDerivAt_id t).const_mul (-(γu + γd))).exp.const_mul
    (p0 - γu / (γu + γd))).const_add (γu / (γu + γd))
  convert h using 1
  · funext s; simp [relaxSol]
  · simp only [relaxSol, id]
    field_simp
    ring

private theorem relaxSol_zero (γu γd p0 : ℝ) : relaxSol γu γd p0 0 = p0 := by
  simp [relaxSol]

/-- Test 2: `γ₊ = γ₋ = 1`, `F± = ±1` give `∫₀^∞ C = 1/2`. -/
example : ∫ t in Ioi 0, sisyphusForceCorrelation 1 (-1) (1 / (1 + 1))
    (relaxSol 1 1 1) (relaxSol 1 1 0) t = 1 / 2 := by
  have h := (twoState_force_correlation 1 1 1 (-1) (by norm_num) (relaxSol 1 1 1)
    (relaxSol 1 1 0) (relaxSol_hasDerivAt 1 1 1 (by norm_num))
    (relaxSol_hasDerivAt 1 1 0 (by norm_num)) (relaxSol_zero 1 1 1)
    (relaxSol_zero 1 1 0)).2.2
  rw [h]
  norm_num

/-- Amplitudes with the lin ⊥ lin σ± intensities. -/
private noncomputable def ampUp (θ : ℝ) : ℂ := (√((1 + Real.cos θ) / 2) : ℝ)
private noncomputable def ampDn (θ : ℝ) : ℂ := (√((1 - Real.cos θ) / 2) : ℝ)

private theorem ampUp_normSq (θ : ℝ) : Complex.normSq (ampUp θ) = (1 + Real.cos θ) / 2 := by
  rw [ampUp, Complex.normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.neg_one_le_cos θ]

private theorem ampDn_normSq (θ : ℝ) : Complex.normSq (ampDn θ) = (1 - Real.cos θ) / 2 := by
  rw [ampDn, Complex.normSq_ofReal, Real.mul_self_sqrt]
  linarith [Real.cos_le_one θ]

/-- Test 1: `Γ = d = 1`, `Ω = √5` give saturation `κ = 1`. -/
private theorem kappa_one : sisyphusKappa 1 (-1) √5 = 1 := by
  rw [sisyphusKappa, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The conditional populations from `+` and from `−` at each phase. -/
private noncomputable def popUp (θ : ℝ) : ℝ → ℝ :=
  relaxSol (sisyphusRateUp 1 (-1) √5 (ampUp θ)) (sisyphusRateDown 1 (-1) √5 (ampDn θ)) 1
private noncomputable def popDn (θ : ℝ) : ℝ → ℝ :=
  relaxSol (sisyphusRateUp 1 (-1) √5 (ampUp θ)) (sisyphusRateDown 1 (-1) √5 (ampDn θ)) 0

private theorem rate_sum_ne (θ : ℝ) :
    sisyphusRateUp 1 (-1) √5 (ampUp θ) + sisyphusRateDown 1 (-1) √5 (ampDn θ) ≠ 0 := by
  rw [(sisyphus_linperp_rates_shifts 1 (-1) √5 θ (ampUp θ) (ampDn θ) (ampUp_normSq θ)
    (ampDn_normSq θ)).2.2.1, kappa_one]
  norm_num

/-- Tests 1 and 3: every hypothesis holds, and the average is `3/4`. -/
example : (∑ j : Fin 4, ∫ t in Ioi 0, sisyphusForceCorrelation
      (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftUp 1 (-1) √5 (ampUp φ) (ampDn φ))
        (((j : ℕ) : ℝ) * π / 4))
      (-(2 * 1) * deriv (fun φ => 1 * sisyphusShiftDown 1 (-1) √5 (ampUp φ) (ampDn φ))
        (((j : ℕ) : ℝ) * π / 4))
      (sisyphusRateUp 1 (-1) √5 (ampUp (((j : ℕ) : ℝ) * π / 4)) /
        (sisyphusRateUp 1 (-1) √5 (ampUp (((j : ℕ) : ℝ) * π / 4)) +
          sisyphusRateDown 1 (-1) √5 (ampDn (((j : ℕ) : ℝ) * π / 4))))
      (popUp (((j : ℕ) : ℝ) * π / 4)) (popDn (((j : ℕ) : ℝ) * π / 4)) t) / 4 = 3 / 4 := by
  rw [sisyphus_diffusion_from_rate_model 1 1 1 1 √5 1 one_pos one_pos kappa_one ampUp ampDn
    ampUp_normSq ampDn_normSq popUp popDn
    (fun θ t => relaxSol_hasDerivAt _ _ 1 (rate_sum_ne θ) t)
    (fun θ t => relaxSol_hasDerivAt _ _ 0 (rate_sum_ne θ) t)
    (fun θ => relaxSol_zero _ _ 1) (fun θ => relaxSol_zero _ _ 0)]
  rw [(sisyphus_friction_diffusion 1 1 1 1 1 one_pos one_pos).2]
  norm_num

end Coelestis.AMOPhysics.AM39DiffusionTest
