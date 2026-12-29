import Coelestis.Elasticity.BoussinesqNormalSuperposition

/-!
# EA-22 · Gaussian pressure synthesis at the surface

The Gaussian pressure with value 1 at the origin belongs to the pressure class. For
Lamé moduli 1 and 1 the derived normal response agrees with the convolution scaled
by the single-half-space compliance `3/(8π)`.
-/

set_option autoImplicit false

open Real MeasureTheory Filter Coelestis.Elasticity
open scoped FourierTransform Topology

private noncomputable def normalTestPressure (x : ℂ) : ℝ := exp (-π * ‖x‖ ^ 2)

private theorem normalTestComplexIntegrable :
    Integrable (fun x : ℂ => Complex.ofReal (normalTestPressure x)) := by
  simpa [normalTestPressure, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_neg] using
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℂ) (b := (π : ℂ)) (by simpa using pi_pos) 0 0)

private theorem normalTestFourier :
    𝓕 (fun x : ℂ => Complex.ofReal (normalTestPressure x)) =
      fun x : ℂ => Complex.ofReal (normalTestPressure x) := by
  funext ξ
  simp only [normalTestPressure, Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_neg]
  rw [fourier_gaussian_innerProductSpace (by simpa using pi_pos) ξ]
  have hPi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  norm_num [Complex.finrank_real_complex, hPi, pow_two] <;>
    congr 1 <;> field_simp [hPi] <;> ring

example (x : ℂ) :
    boussinesqInwardSuperposition 1 1 normalTestPressure x 0 =
      Complex.ofReal (3 / (8 * π) * ∫ y : ℂ, normalTestPressure y * ‖y - x‖⁻¹) := by
  have hNorm (y : ℂ) : ‖Complex.ofReal (normalTestPressure y)‖ = normalTestPressure y :=
    Complex.norm_of_nonneg (exp_pos _).le
  have hReal : Integrable normalTestPressure := by
    simpa only [hNorm] using normalTestComplexIntegrable.norm
  have hF : Integrable (𝓕 (fun y : ℂ => Complex.ofReal (normalTestPressure y))) := by
    rw [normalTestFourier]
    exact normalTestComplexIntegrable
  have hBound (y : ℂ) : |normalTestPressure y| ≤ 1 := by
    unfold normalTestPressure
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _))
  have h := boussinesq_inward_superposition_trace (lam := 1) (μ := 1) (E := 5 / 2) (ν := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (p := normalTestPressure) (by unfold normalTestPressure; fun_prop) hReal hF
    zero_le_one hBound x
  refine h.2.1.trans ?_
  congr 1
  field_simp [pi_ne_zero] <;> ring
