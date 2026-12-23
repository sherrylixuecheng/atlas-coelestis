import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Exchange of stabilities for a free-free Boussinesq mode (FL-45)

For a positive squared total wavenumber q, positive squared horizontal
wavenumber a, and positive Prandtl number Pr, supply the characteristic equation
(q + σ)(q + σ/Pr)q = Ra a from the linearized vertical velocity and temperature
mode equations. A root in the closed right half-plane must be real, and such
a root exists exactly at or above the stationary neutral curve q³/a.
This is the modal statement, with the characteristic equation as input.
-/

namespace Coelestis.ContinuumMechanics

/-- A nondecaying mode has zero imaginary frequency and lies at or above the
stationary neutral Rayleigh number. -/
theorem rayleigh_benard_nondamped_mode_real {q a Pr Ra : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hPr : 0 < Pr) {σ : ℂ} (hσ : 0 ≤ σ.re)
    (hdisp : (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
      ((Pr * Ra * a : ℝ) : ℂ)) :
    σ.im = 0 ∧ q ^ 3 / a ≤ Ra := by
  have him := congrArg Complex.im hdisp
  simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_im,
    Complex.ofReal_re, add_zero, mul_zero, zero_add] at him
  have hfactor : 0 < (σ.re + q) + (σ.re + Pr * q) := by positivity
  have hi : σ.im = 0 := by
    have hz : σ.im * ((σ.re + q) + (σ.re + Pr * q)) * q = 0 := by
      linear_combination him
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hq.ne')).resolve_right
      hfactor.ne')
  refine ⟨hi, (div_le_iff₀ ha).mpr ?_⟩
  have hre := congrArg Complex.re hdisp
  simp only [Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_im,
    Complex.ofReal_re, add_zero, mul_zero, sub_zero, hi] at hre
  have hprod : q * (Pr * q) ≤ (σ.re + q) * (σ.re + Pr * q) :=
    mul_le_mul (by linarith) (by linarith) (mul_nonneg hPr.le hq.le) (by positivity)
  have hbound := mul_le_mul_of_nonneg_right hprod hq.le
  rw [hre] at hbound
  have hcancel : Pr * q ^ 3 ≤ Pr * (Ra * a) := by
    convert hbound using 1 <;> ring
  exact le_of_mul_le_mul_left hcancel hPr

/-- At or above the stationary neutral curve, the real growth rate given by the
larger quadratic root is nonnegative and solves the characteristic equation. -/
theorem rayleigh_benard_nondamped_mode_exists {q a Pr Ra : ℝ} (hq : 0 < q)
    (ha : 0 < a) (hPr : 0 < Pr) (hRa : q ^ 3 / a ≤ Ra) :
    ∃ σ : ℝ, 0 ≤ σ ∧ (σ + q) * (σ + Pr * q) * q = Pr * Ra * a := by
  have hRa' := (div_le_iff₀ ha).mp hRa
  let c := q + Pr * q
  let d := Pr * (Ra * a - q ^ 3) / q
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hPr.le (sub_nonneg.mpr hRa')) hq.le
  have hD : 0 ≤ c ^ 2 + 4 * d := by positivity
  have hs := Real.sq_sqrt hD
  have hb : c ≤ Real.sqrt (c ^ 2 + 4 * d) := by
    apply (Real.le_sqrt hc hD).2
    linarith
  let σ := (Real.sqrt (c ^ 2 + 4 * d) - c) / 2
  have hquad : σ ^ 2 + c * σ = d := by
    dsimp only [σ]
    nlinarith only [hs]
  refine ⟨σ, div_nonneg (sub_nonneg.mpr hb) (by norm_num), ?_⟩
  have hscaled := congrArg (fun x : ℝ ↦ x * q) hquad
  dsimp [d] at hscaled
  rw [div_mul_cancel₀ _ hq.ne'] at hscaled
  dsimp [c] at hscaled
  linear_combination hscaled

end Coelestis.ContinuumMechanics
