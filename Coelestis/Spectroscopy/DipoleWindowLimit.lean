import Mathlib

/-!
# SP-13 · Infinite-record limit of the lag-window spectrum

The rectangular observation window of duration n+1 gives the triangular
lag weight max(0,1−|t|/(n+1)). Dominated convergence for integrable complex
autocorrelation gives the two-sided Fourier line shape. This is the spectral
limit after reduction to lags. The random-process Fubini reduction and
optical susceptibility relation are not assumed to follow from it.
-/

open MeasureTheory Filter Complex
open scoped Topology FourierTransform
set_option autoImplicit false
namespace Coelestis.Spectroscopy

noncomputable def dipoleLagWindow (n : ℕ) (t : ℝ) : ℝ := max 0 (1 - |t| / ((n : ℝ) + 1))

theorem dipoleLagWindow_bounds (n : ℕ) (t : ℝ) :
    0 ≤ dipoleLagWindow n t ∧ dipoleLagWindow n t ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- Ordinary frequency ν uses exp(−2πiνt). -/
theorem dipole_lag_spectrum_limit {C : ℝ → ℂ} (hC : Integrable C) (ν : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindow n t : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t)) atTop (𝓝 (𝓕 C ν)) := by
  let g := fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t
  have hg : Integrable g := by
    have hc : Continuous (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * ν) * I)) :=
      by fun_prop
    exact hC.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [Real.fourier_real_eq_integral_exp_smul]
  change Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindow n t : ℂ) * g t)
    atTop (𝓝 (∫ t, g t))
  refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) ?_ hg.norm ?_ ?_
  · intro n
    have hw : Continuous (fun t => (dipoleLagWindow n t : ℂ)) := by
      unfold dipoleLagWindow
      fun_prop
    exact hw.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro n
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dipoleLagWindow_bounds n t).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (dipoleLagWindow_bounds n t).2
  · filter_upwards with t
    have hw : Tendsto (fun n => dipoleLagWindow n t) atTop (𝓝 1) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t|
      simpa [dipoleLagWindow, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hw).mul_const (g t)


end Coelestis.Spectroscopy
