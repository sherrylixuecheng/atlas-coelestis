import Coelestis.Elasticity.BoussinesqDirectNormalTrace

/-!
# EA-22 · Direct normal traction trace for Gaussian pressure

The normal traction multiplier has surface trace one at the centre
for a unit Gaussian pressure.
-/

set_option autoImplicit false

open Real Set MeasureTheory Filter Coelestis.Elasticity
open scoped Topology

private noncomputable def gaussianTracePressure (x : ℂ) : ℝ := exp (-‖x‖ ^ 2)

example : Tendsto (boussinesqNormalTractionMultiplier gaussianTracePressure 0)
    (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
  have hInt : Integrable gaussianTracePressure := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := 1) (by norm_num) 0 0).norm
    change Integrable (fun x : ℂ => exp (-‖x‖ ^ 2))
    simpa [Complex.norm_exp, Complex.mul_re, pow_two] using h
  have hBounds (y : ℂ) : 0 ≤ gaussianTracePressure y ∧ gaussianTracePressure y ≤ 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))⟩
  simpa [gaussianTracePressure] using boussinesq_normal_traction_multiplier_trace
    (by unfold gaussianTracePressure; fun_prop) hInt hBounds 0

example : Tendsto (fun z => boussinesqShearTractionMultiplier gaussianTracePressure 1 0 z)
    (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hInt : Integrable gaussianTracePressure := by
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := 1) (by norm_num) 0 0).norm
    change Integrable (fun x : ℂ => exp (-‖x‖ ^ 2))
    simpa [Complex.norm_exp, Complex.mul_re, pow_two] using h
  exact boussinesq_shear_traction_multiplier_trace (by unfold gaussianTracePressure; fun_prop)
    hInt zero_le_one (fun y => by
      rw [gaussianTracePressure, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact neg_nonpos.mpr (sq_nonneg _)) 1 0
