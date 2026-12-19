import Coelestis.NuclearPhysics.GamowPeak

/-!
# Tests for the Gamow peak

Fixture `kT = 1`, `E_G = 4`: `√E_G kT/2 = 1`, so `E₀ = 1`, `φ(1) = −1 − 2 = −3`,
`φ(4) = −4 − 1 = −5`, and the width is `Δ = 4√(1/3)`, `Δ² = 16/3`.
-/

namespace Coelestis.NuclearPhysics.Test

open Coelestis.NuclearPhysics

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

/-- Known answer: `E₀ = (√4 · 1/2)^{2/3} = 1`. -/
example : gamowPeakEnergy 1 4 = 1 := by
  rw [gamowPeakEnergy, sqrt_four]; norm_num

/-- Known answers: `φ(1) = −3` and `φ(4) = −5`. -/
example : gamowExponent 1 4 1 = -3 ∧ gamowExponent 1 4 4 = -5 := by
  refine ⟨?_, ?_⟩
  · rw [gamowExponent, div_one, sqrt_four]; norm_num
  · rw [gamowExponent, div_self (by norm_num : (4 : ℝ) ≠ 0), Real.sqrt_one]; norm_num

/-- Known answer: `Δ² = 16 E₀ kT/3 = 16/3`. -/
example : gamowPeakWidth 1 4 ^ 2 = 16 / 3 := by
  have hE : gamowPeakEnergy 1 4 = 1 := by rw [gamowPeakEnergy, sqrt_four]; norm_num
  rw [gamowPeakWidth, hE, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Non-vacuity: the hypotheses hold at `E = 4 ≠ E₀ = 1`, and `f(4) < f(1)`. -/
example : gamowIntegrand 1 4 4 < gamowIntegrand 1 4 (gamowPeakEnergy 1 4) := by
  have hE : gamowPeakEnergy 1 4 = 1 := by rw [gamowPeakEnergy, sqrt_four]; norm_num
  exact gamow_peak_unique_max (by norm_num) (by norm_num) (by norm_num) (by rw [hE]; norm_num)

/-- Non-vacuity of the stationarity statement at the fixture. -/
example : -1 / (1 : ℝ) + Real.sqrt 4 / (2 * gamowPeakEnergy 1 4 * Real.sqrt (gamowPeakEnergy 1 4))
    = 0 :=
  (gamow_peak_stationary_width (by norm_num) (by norm_num)).1

end Coelestis.NuclearPhysics.Test
