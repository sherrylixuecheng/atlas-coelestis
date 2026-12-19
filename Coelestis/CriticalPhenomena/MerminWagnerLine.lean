import Mathlib

/-!
# CP-11 · One-dimensional infrared estimate

In units of unit stiffness, a field mass h cuts off a momentum integral
whose integrand is at least 1/(2h) on the interval from zero to √h.
This gives a quantitative order-parameter bound with a fourth-root
field scale whenever the one-dimensional thermodynamic infrared
inequality holds. Deriving that inequality from the spin Hamiltonian
requires the finite-volume Bogoliubov argument and limit.
-/

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

/-- One-sided momentum integral for the one-dimensional infrared estimate. -/
noncomputable def merminWagnerLineIntegral (R h : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, (r ^ 2 + h)⁻¹

/-- Restricting the integral to the interval up to the square-root scale
exhibits divergence of order at least the inverse square root. -/
theorem merminWagner_line_integral_lower (R h : ℝ) (hh : 0 < h)
    (hR : Real.sqrt h ≤ R) :
    1 / (2 * Real.sqrt h) ≤ merminWagnerLineIntegral R h := by
  let f : ℝ → ℝ := fun r => (r ^ 2 + h)⁻¹
  have hf (r : ℝ) : 0 < r ^ 2 + h := by positivity
  have hcont : Continuous f := (by fun_prop : Continuous (fun r : ℝ => r ^ 2 + h)).inv₀
    (fun r => (hf r).ne')
  have hs : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  calc
    1 / (2 * Real.sqrt h) = ∫ r in (0 : ℝ)..Real.sqrt h, (2 * h)⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [hs.ne', hh.ne'] <;> nlinarith only [hsq]
    _ ≤ ∫ r in (0 : ℝ)..Real.sqrt h, f r := by
      apply intervalIntegral.integral_mono_on hs.le
        (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      intro r hr
      have hsub := pow_le_pow_left₀ hr.1 hr.2 2
      apply inv_anti₀ (hf r)
      linarith
    _ ≤ merminWagnerLineIntegral R h := by
      apply intervalIntegral.integral_mono_interval le_rfl hs.le hR
      · exact Filter.Eventually.of_forall (fun r => (inv_pos.2 (hf r)).le)
      · exact hcont.intervalIntegrable _ _

/-- Quantitative suppression in the one-dimensional thermodynamic
infrared inequality at positive field. -/
theorem merminWagner_line_order_bound (m R h K : ℝ) (hh : 0 < h)
    (hR : Real.sqrt h ≤ R) (hbound : m ^ 2 * merminWagnerLineIntegral R h ≤ K) :
    m ^ 2 ≤ 2 * K * Real.sqrt h := by
  have hlower := merminWagner_line_integral_lower R h hh hR
  have hestimate := (mul_le_mul_of_nonneg_left hlower (sq_nonneg m)).trans hbound
  rw [mul_one_div] at hestimate
  have h' := (div_le_iff₀ (show 0 < 2 * Real.sqrt h by positivity)).1 hestimate
  linarith

end Coelestis.CriticalPhenomena
