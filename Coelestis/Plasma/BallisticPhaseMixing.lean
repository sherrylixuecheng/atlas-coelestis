import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Ballistic phase mixing of a uniform velocity profile (PL-27)

In force-free streaming, a spatial Fourier component at dimensionless time
r acquires the velocity-dependent unit phase exp(i r v). For a uniform
profile on [-1,1], the velocity average equals the normalized integral over
[-r,r] after putting s = r v. Its sinc envelope is bounded by 1/r for r > 0.
This addresses only free-streaming cancellation, with no self-consistent
electric field or Landau dispersion relation.
-/

set_option autoImplicit false

open scoped Interval

namespace Coelestis.Plasma

/-- The normalized oscillatory integral in the phase coordinate. -/
noncomputable def ballisticPhaseAverage (r : ℝ) : ℂ :=
  (∫ s in -r..r, Complex.exp ((s : ℂ) * Complex.I)) / (2 * (r : ℂ))

/-- The velocity average is sinc and has an inverse-time decay bound. -/
theorem ballisticPhaseAverage_eq_sinc_and_bound {r : ℝ} (hr : 0 < r) :
    ballisticPhaseAverage r = (Real.sinc r : ℂ) ∧ ‖ballisticPhaseAverage r‖ ≤ 1 / r := by
  have hExact : ballisticPhaseAverage r = (Real.sinc r : ℂ) := by
    rw [ballisticPhaseAverage, integral_exp_mul_I_eq_sinc]
    have hCast : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hCast] <;> ring
  refine ⟨hExact, ?_⟩
  rw [hExact, Complex.norm_real, Real.norm_eq_abs, Real.sinc_of_ne_zero hr.ne',
    abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one r) hr.le

end Coelestis.Plasma
