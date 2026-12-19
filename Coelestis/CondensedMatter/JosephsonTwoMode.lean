import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Josephson current and phase rate from a two-mode junction (CD-21)

Write the amplitudes as r₁ exp(i θ₁), r₂ exp(i θ₂). The two complex equations
are the corresponding Schrödinger equations after removing each mode's local
phase, with real transfer matrix element K and onsite energies E₁ and E₂.
The imaginary part yields the charge flow into mode 1 from the derivative
2 r₁ r₁′ of its population. The real parts yield the relative phase rate.
At balanced instantaneous amplitudes the coupling shifts cancel, leaving
the voltage contribution E₁ − E₂ = 2 e V. This is a phenomenological
two-mode calculation outside the microscopic tunneling derivation.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- At balanced positive amplitudes, the two-mode junction gives the Josephson
sinusoidal current and voltage-driven relative phase rate. -/
theorem josephson_twoMode_balanced
    (ℏ e V K E₁ E₂ r r₁' r₂' θ₁' θ₂' φ : ℝ)
    (hℏ : 0 < ℏ) (hr : 0 < r) (hVoltage : E₁ - E₂ = 2 * e * V)
    (hMode₁ : -(ℏ : ℂ) * (r : ℂ) * θ₁' + Complex.I * ℏ * r₁' =
      (E₁ : ℂ) * r + (K : ℂ) * r * Complex.exp ((φ : ℂ) * Complex.I))
    (hMode₂ : -(ℏ : ℂ) * (r : ℂ) * θ₂' + Complex.I * ℏ * r₂' =
      (E₂ : ℂ) * r + (K : ℂ) * r * Complex.exp ((-φ : ℝ) * Complex.I)) :
    (2 * e) * (2 * r * r₁') = ((2 * e) * (2 * K * r ^ 2 / ℏ)) * Real.sin φ ∧
      θ₂' - θ₁' = 2 * e * V / ℏ := by
  have hTransfer := congrArg Complex.im hMode₁
  have hPhase₁ := congrArg Complex.re hMode₁
  have hPhase₂ := congrArg Complex.re hMode₂
  rw [Complex.exp_mul_I] at hTransfer hPhase₁ hPhase₂
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.cos_ofReal_re] at hTransfer hPhase₁ hPhase₂
  constructor
  · have hAmplitude : r₁' = K * r * Real.sin φ / ℏ := by
      apply (eq_div_iff hℏ.ne').2
      simpa only [mul_comm r₁' ℏ] using hTransfer
    rw [hAmplitude]
    ring
  · apply (eq_div_iff hℏ.ne').2
    have hBalance : ((θ₂' - θ₁') * ℏ - (E₁ - E₂)) * r = 0 := by
      linear_combination hPhase₁ - hPhase₂
    have hRate := (mul_eq_zero.mp hBalance).resolve_right hr.ne'
    linarith

end Coelestis.CondensedMatter
