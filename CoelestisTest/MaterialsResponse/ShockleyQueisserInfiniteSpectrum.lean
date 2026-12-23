import Coelestis.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-! # Positive-temperature example and zero-voltage check. -/
set_option autoImplicit false
namespace Coelestis.MaterialsResponse

open Filter MeasureTheory Set
open scoped Topology

example : IntegrableOn (planckPhotonSpectrum 1) (Ioi 2) :=
  planck_photonSpectrum_integrableOn 1 2 (by norm_num) (by norm_num)

example : Tendsto (fun c => spectralWindowEfficiency 2 1 c 1 1 1 (1, 0)) atTop (𝓝 0) := by
  simpa using spectralWindowEfficiency_tendsto 2 1 1 1 1 1 0
    (by norm_num) (by norm_num) (by norm_num)


/-- Non-zero voltage and unequal parameters: source `3`, cell `1`, gain `2`, emission `5`,
incident `4`, gap `2`, voltage `1/2`. -/
example : Tendsto (fun c => spectralWindowEfficiency 3 1 c 2 5 4 (2, 1 / 2)) atTop
    (𝓝 ((1 / 2) * (2 * (∫ e in Ioi 2, planckPhotonSpectrum 3 e) -
      5 * (∫ e in Ioi 2, planckPhotonSpectrum 1 e) * (Real.exp (1 / 2) - 1)) / 4)) :=
  spectralWindowEfficiency_tendsto 3 1 2 5 4 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- Known answer: at a cutoff equal to the gap the window is empty and the efficiency is `0`. -/
example : spectralWindowEfficiency 3 1 2 2 5 4 (2, 1 / 2) = 0 := by
  simp [spectralWindowEfficiency]

/-- Known answer for the spectrum: `planckPhotonSpectrum 3 (3 log 2) = 9 (log 2)²`. -/
example : planckPhotonSpectrum 3 (3 * Real.log 2) = 9 * Real.log 2 ^ 2 := by
  unfold planckPhotonSpectrum
  rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.exp_log (by norm_num)]
  ring

end Coelestis.MaterialsResponse
