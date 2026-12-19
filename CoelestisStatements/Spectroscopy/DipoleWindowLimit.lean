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
  sorry

/-- Ordinary frequency ν uses exp(−2πiνt). -/
theorem dipole_lag_spectrum_limit {C : ℝ → ℂ} (hC : Integrable C) (ν : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, (dipoleLagWindow n t : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * t * ν) * I) * C t)) atTop (𝓝 (𝓕 C ν)) := by
  sorry

end Coelestis.Spectroscopy
