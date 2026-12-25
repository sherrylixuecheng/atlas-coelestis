import Coelestis.QuantumFieldTheory.UnruhAbelMellinIntegral

/-! # QF-24 · Complex damping and the Planck normalization at `σ = ω = 1`

Witness (W): at `σ = 1`, `ω = 1` the upper Abel coefficient `M(i) = i^{-1-i} Γ(1+i)` is nonzero,
and `|M(-i)| = e^{-π}|M(i)|`, so `D = |M(i)|² - |M(-i)|² > 0`; the real normalization
`c = 1/√D` satisfies the Bogoliubov condition `hn`, and `unruh_abel_coefficients_planck` applies.
The Abel-limit theorem is applied at the same `σ, ω`.

Known answers (K): the normalized occupation is `1/(e^{2π} - 1)`; and at `σ = 1`, `ω = 0` the
complex-damped integral with `z = 1 + i` is the elementary Laplace value `(1 + i)⁻¹`.
-/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

open Complex Filter
open scoped Topology

-- Known answer: a nonreal damping reproduces `∫₀^∞ e^{-z t} dt = 1/z`.
example : unruhDampedMellin 1 0 (1 + Complex.I) = (1 + Complex.I)⁻¹ := by
  rw [unruh_mellin_complex_damping 1 0 zero_lt_one _ (by simp)]
  simp [unruhMellinCoefficient, Complex.cpow_neg_one, Complex.Gamma_one]

-- Witness: both Abel limits at `σ = ω = 1`.
example :
    Tendsto (fun ε : ℝ => unruhDampedMellin 1 1 ((ε : ℂ) + I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient 1 1 I)) ∧
    Tendsto (fun ε : ℝ => unruhDampedMellin 1 1 ((ε : ℂ) - I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient 1 1 (-I))) :=
  unruh_mellin_integral_abel_limits 1 1 one_pos

-- Witness and known answer: an explicit normalization meets `hn`, giving the Planck occupation.
example : ∃ c : ℂ,
    ‖c * unruhMellinCoefficient 1 1 I‖ ^ 2 - ‖c * unruhMellinCoefficient 1 1 (-I)‖ ^ 2 = 1 ∧
      ‖c * unruhMellinCoefficient 1 1 (-I)‖ ^ 2 = 1 / (Real.exp (2 * Real.pi * 1) - 1) := by
  set a := ‖unruhMellinCoefficient 1 1 I‖ with ha_def
  set b := ‖unruhMellinCoefficient 1 1 (-I)‖ with hb_def
  have hb : b = Real.exp (-Real.pi * 1) * a := unruh_mellin_boundary_amplitude_ratio 1 1
  have ha : 0 < a := by
    apply norm_pos_iff.mpr
    unfold unruhMellinCoefficient
    refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by simp))
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]
    exact Complex.exp_ne_zero _
  have hexp : Real.exp (-Real.pi * 1) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -Real.pi * 1 < 0 by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hexp0 : 0 < Real.exp (-Real.pi * 1) := Real.exp_pos _
  set D := a ^ 2 - b ^ 2 with hD_def
  have hD : 0 < D := by
    rw [hD_def, hb]
    have hlt : Real.exp (-Real.pi * 1) * a < a := by nlinarith
    have hsq : (Real.exp (-Real.pi * 1) * a) ^ 2 < a ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    linarith
  set c : ℂ := (((Real.sqrt D)⁻¹ : ℝ) : ℂ)
  have hcn : ∀ z : ℂ, ‖c * z‖ ^ 2 = ‖z‖ ^ 2 / D := by
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos (Real.sqrt_pos.2 hD), mul_pow, inv_pow, Real.sq_sqrt hD.le]
    ring
  have hn : ‖c * unruhMellinCoefficient 1 1 I‖ ^ 2 -
      ‖c * unruhMellinCoefficient 1 1 (-I)‖ ^ 2 = 1 := by
    rw [hcn, hcn, ← ha_def, ← hb_def, ← sub_div, div_self hD.ne']
  exact ⟨c, hn, unruh_abel_coefficients_planck 1 1 one_pos c hn⟩

end Coelestis.QuantumFieldTheory
