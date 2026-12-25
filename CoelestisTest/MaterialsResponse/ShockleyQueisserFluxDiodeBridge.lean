import Coelestis.MaterialsResponse.ShockleyQueisserFluxDiodeBridge

/-! # Shockley–Queisser finite-window flux and diode optimum on concrete data

Witness (W): source temperature `6`, cell temperature `1/2` (in units of the energy scale),
absorption window `[g, cutoff] = [1, 2]`, gain `1` and emission `1`. Both Planck window integrals
are proved positive (the integrand `e² / (exp(e/T) - 1)` is continuous and positive on the
window), so `finiteWindow_flux_to_diode` applies and yields the optimal voltage with all its
properties.

Known answers (K): `finiteWindowPlanckSpectrum 1 (log 2) = (log 2)²` since `exp(log 2) - 1 = 1`;
and the diode power vanishes at zero voltage.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

-- Known answer: the Planck spectrum at `T = 1`, `E = log 2`.
example : finiteWindowPlanckSpectrum 1 (Real.log 2) = Real.log 2 ^ 2 := by
  simp only [finiteWindowPlanckSpectrum, div_one]
  rw [Real.exp_log (by norm_num)]
  norm_num

-- Known answer: no power at zero voltage.
example : finiteWindowDiodePower 6 (1 / 2) 2 1 1 1 0 = 0 := by
  simp [finiteWindowDiodePower]

private theorem planck_window_pos (T : ℝ) (hT : 0 < T) :
    0 < ∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum T e := by
  have hden : ∀ e ∈ Icc (1 : ℝ) 2, Real.exp (e / T) - 1 ≠ 0 := by
    intro e he
    have : 1 < Real.exp (e / T) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (div_pos (by linarith [he.1]) hT)
    linarith
  have hcont : ContinuousOn (finiteWindowPlanckSpectrum T) (Icc 1 2) := by
    unfold finiteWindowPlanckSpectrum
    exact (continuousOn_pow 2).div
      ((Real.continuous_exp.comp (continuous_id.div_const T)).continuousOn.sub
        continuousOn_const) hden
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (hcont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  · intro e he
    unfold finiteWindowPlanckSpectrum
    have : 1 < Real.exp (e / T) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (div_pos (by linarith [he.1]) hT)
    exact div_pos (by nlinarith [he.1]) (by linarith)
  · norm_num

-- Witness: the optimal-voltage theorem on the concrete window.
example : ∃ v : ℝ, 0 < v ∧
      v < Real.log (1 +
        (1 * (∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum 6 e)) /
          (1 * (∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum (1 / 2) e))) ∧
      (1 + v) * Real.exp v = 1 +
        (1 * (∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum 6 e)) /
          (1 * (∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum (1 / 2) e)) ∧
      finiteWindowDiodePower 6 (1 / 2) 2 1 1 1 v =
        (1 * (∫ e in (1 : ℝ)..2, finiteWindowPlanckSpectrum (1 / 2) e)) *
          Real.exp v * v ^ 2 ∧
      ∀ u : ℝ, 0 ≤ u → u ≠ v →
        finiteWindowDiodePower 6 (1 / 2) 2 1 1 1 u <
          finiteWindowDiodePower 6 (1 / 2) 2 1 1 1 v :=
  finiteWindow_flux_to_diode 6 (1 / 2) 2 1 1 1 one_pos one_pos
    (planck_window_pos 6 (by norm_num)) (planck_window_pos (1 / 2) (by norm_num))

end Coelestis.MaterialsResponse
