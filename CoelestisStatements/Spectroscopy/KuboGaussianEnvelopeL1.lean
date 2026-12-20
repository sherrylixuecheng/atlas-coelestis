import CoelestisStatements.Spectroscopy.KuboCovarianceIntegrability

/-!
# SP-13 · L1 Gaussian Kubo envelope

For nonzero modulation strength and positive correlation time, the explicit
Gaussian Kubo envelope has an exponential tail and is integrable on the full
lag axis. This is an analytic statement only and makes no measurability claim
about a stochastic process.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy

theorem kubo_gaussian_envelope_integrable (Δ τ ω₀ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ) :
    Integrable (fun u : ℝ =>
      Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) *
        (Real.exp (-(Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|u| / τ) + |u| / τ - 1))) : ℂ)) := by
  let γ : ℝ := Δ ^ 2 * τ
  have hγ : 0 < γ := mul_pos (sq_pos_of_ne_zero hΔ) hτ
  have hEnv := kubo_covariance_envelope_integrable γ hγ
  have hDom : Integrable (fun u : ℝ =>
      Real.exp (Δ ^ 2 * τ ^ 2) * Real.exp (-γ * |u|)) := by
    exact hEnv.const_mul (Real.exp (Δ ^ 2 * τ ^ 2))
  apply hDom.mono'
  · fun_prop
  · filter_upwards with u
    simp only [Complex.norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, zero_mul, sub_zero,
      mul_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hlin : 0 ≤ Real.exp (-|u| / τ) := (Real.exp_pos _).le
    have htail : γ * |u| - Δ ^ 2 * τ ^ 2 ≤
        Δ ^ 2 * τ ^ 2 * (Real.exp (-|u| / τ) + |u| / τ - 1) := by
      dsimp [γ]
      have hτne : τ ≠ 0 := ne_of_gt hτ
      have hrel : Δ ^ 2 * τ * |u| = Δ ^ 2 * τ ^ 2 * (|u| / τ) := by
        field_simp
      rw [hrel]
      have hExp : 0 ≤ Real.exp (-|u| / τ) + |u| / τ - 1 := by
        have h := Real.add_one_le_exp (-|u| / τ)
        have hcancel : -|u| / τ + |u| / τ = 0 := by ring
        linarith
      have hA : 0 ≤ Δ ^ 2 * τ ^ 2 :=
        mul_nonneg (sq_nonneg Δ) (sq_nonneg τ)
      have hprod : 0 ≤ Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|u| / τ) + |u| / τ - 1) :=
        mul_nonneg hA hExp
      nlinarith
    rw [Real.exp_neg]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.exp_pos _).le]
    simp only [Real.exp_zero, one_mul, ← Real.exp_neg]
    conv_rhs => rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [htail]

end Coelestis.Spectroscopy
