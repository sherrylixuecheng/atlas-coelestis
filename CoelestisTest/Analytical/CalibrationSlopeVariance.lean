import Coelestis.Analytical.CalibrationSlopeVariance

/-! Tests for AN-08: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Analytical

open MeasureTheory ProbabilityTheory

/-- Known value: for the standards `0, 1, 2` one has `S_xx = 2`. -/
example : calSxx (![0, 1, 2] : Fin 3 → ℝ) = 2 := by
  norm_num [calSxx, calMean, Fin.sum_univ_three]

/-- Two standards `0, 1` with a common error: the slope has no scatter. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    Var[fun ω => lsSlope (![0, 1] : Fin 2 → ℝ)
      (fun i => 3 + 2 * (![0, 1] : Fin 2 → ℝ) i + Z ω); P] = 0 :=
  variance_lsSlope_common_error ⟨0, 1, by norm_num⟩ 3 2 Z

/-- Error-free readings satisfy the hypotheses with `v = 0`. -/
example : Var[fun ω : Unit => lsSlope (![0, 1] : Fin 2 → ℝ)
      (fun i => 3 + 2 * (![0, 1] : Fin 2 → ℝ) i + (fun _ : Unit => (0 : ℝ)) ω);
      Measure.dirac ()] = 0 / calSxx (![0, 1] : Fin 2 → ℝ) := by
  refine variance_lsSlope (e := fun _ _ => (0 : ℝ)) ⟨0, 1, by norm_num⟩ 3 2 0
    (fun _ => memLp_const 0) (fun i j => ?_)
  simp [covariance]

end Coelestis.Analytical
