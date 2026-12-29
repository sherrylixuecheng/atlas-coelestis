import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# CE-10 · Downstream Graetz limit for a countable mode expansion

In units of the tube radius, a separated temperature mode R has radial flux
rR' with derivative −λ²r(1−r²)R. Integrating identifies its wall gradient
from its mixing-cup average. For absolutely summable bulk and flux amplitudes,
the simple slowest mode controls the limiting diameter-based Nusselt number
λ₀²/2. The spectrum, completeness and numerical value of λ₀ are not derived.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology
namespace Coelestis.ChemicalEngineering

/-- Flux identity for the radial Graetz eigen-equation with regular axis. -/
theorem graetz_mode_flux (R J : ℝ → ℝ) («λ₀» : ℝ) (hc : Continuous R) (h0 : J 0 = 0)
    (hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt J (-(«λ₀» ^ 2) * (r * (1 - r ^ 2) * R r)) r) :
    -2 * J 1 = («λ₀» ^ 2 / 2) * (4 * ∫ r in (0 : ℝ)..1, r * (1 - r ^ 2) * R r) := by
  have hi : Continuous (fun r : ℝ => -(«λ₀» ^ 2) * (r * (1 - r ^ 2) * R r)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, h0, sub_zero] at h
  rw [← h]
  ring

/-- The higher-mode amplitudes vanish after removing the leading exponential.
No uniform spectral gap is needed. -/
theorem graetz_tail_zero (a gap : ℕ → ℝ) (ha : Summable a) (hg : ∀ j, 0 < gap j) :
    Tendsto (fun z : ℝ => ∑' j, a j * Real.exp (-(gap j * z))) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => ∑' j, a j * Real.exp (-(gap j * z))) atTop
      (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun z j => a j * Real.exp (-(gap j * z))) ha.norm ?_ ?_
    · intro j
      simpa [Function.comp_def] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hg j))).const_mul (a j)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      intro j
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (hg j).le hz)))
  simpa using h

/-- Bulk and wall-flux coefficients use the same leading eigenfunction amplitude.
The common exponential has already been divided out of the ratio. -/
theorem graetz_nusselt_limit («λ₀» b : ℝ) (u v gap : ℕ → ℝ)
    (hb : b ≠ 0) (hu : Summable u) (hv : Summable v) (hg : ∀ j, 0 < gap j) :
    Tendsto (fun z : ℝ =>
      ((«λ₀» ^ 2 / 2) * b + ∑' j, v j * Real.exp (-(gap j * z))) /
      (b + ∑' j, u j * Real.exp (-(gap j * z)))) atTop (𝓝 («λ₀» ^ 2 / 2)) := by
  have hn := (graetz_tail_zero v gap hv hg).const_add ((«λ₀» ^ 2 / 2) * b)
  have hd := (graetz_tail_zero u gap hu hg).const_add b
  have h := hn.div hd (by simpa using hb)
  simp only [add_zero, mul_div_cancel_right₀ _ hb] at h
  exact h.congr (fun _ => rfl)

end Coelestis.ChemicalEngineering
