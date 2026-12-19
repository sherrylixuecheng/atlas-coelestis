import Coelestis.ChemicalEngineering.TanksInSeries

/-!
# Tests for the tanks-in-series residence-time distribution (CE-08 extension)

1. **Non-vacuity.** `N = 2 ≥ 1`, `τ = 1 > 0`: the RTD integrates to one, has mean `1` and
   variance `1/2`.
2. **Known answers.** For `N = 2`, `E(t) = 4 t e^{−2t}`; for `N = 1` the RTD is Mathlib's
   exponential density with rate `1/τ` (the CE-08 RTD) on `t ≥ 0`; the first tank starts at
   `N/τ` and the second at `0`.
-/

namespace Coelestis.ChemicalEngineering.Test

open Coelestis.ChemicalEngineering MeasureTheory Set

/-- Test 1: moments for `N = 2`, `τ = 1`. -/
example : ∫ t in Ioi (0 : ℝ), tanksInSeriesRTD 2 1 t = 1 ∧
    ∫ t in Ioi (0 : ℝ), t * tanksInSeriesRTD 2 1 t = 1 ∧
    ∫ t in Ioi (0 : ℝ), (t - 1) ^ 2 * tanksInSeriesRTD 2 1 t = 1 / 2 := by
  have h := tanksInSeriesRTD_moments (N := 2) (τ := 1) (by norm_num) one_pos
  norm_num at h ⊢
  exact h

/-- Test 2a: the two-tank density is `4 t e^{−2t}`. -/
example (t : ℝ) : tanksInSeriesRTD 2 1 t = 4 * t * Real.exp (-2 * t) := by
  show tankOutlet 2 1 1 t = _
  simp only [tankOutlet, Nat.cast_ofNat, div_one, pow_one, Nat.factorial_one, Nat.cast_one]
  ring

/-- Test 2b: one tank gives the exponential RTD of rate `1/τ` (CE-08). -/
example {τ t : ℝ} (ht : 0 ≤ t) :
    tanksInSeriesRTD 1 τ t = ProbabilityTheory.exponentialPDFReal (1 / τ) t := by
  simp [tanksInSeriesRTD, tankOutlet, ProbabilityTheory.exponentialPDFReal,
    ProbabilityTheory.gammaPDFReal, ht]

/-- Test 2c: initial values of the first two tanks. -/
example : tankOutlet 3 2 0 0 = 3 / 2 ∧ tankOutlet 3 2 1 0 = 0 :=
  ⟨by rw [(tankOutlet_first 3 2 0).2]; norm_num, (tankOutlet_succ 3 2 0 0).2⟩

end Coelestis.ChemicalEngineering.Test
