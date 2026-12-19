import Coelestis.GeneralRelativity.NullCutChartJacobian

/-! Known-answer checks for `NullCutChartJacobian`. -/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open MeasureTheory Set
open scoped ENNReal

example :
    (∫⁻ x in ((id : ℝ → ℝ) '' Icc 0 1 ∪ (id : ℝ → ℝ) '' ∅), (1 : ℝ≥0∞)) = 1 := by
  rw [null_cut_chart_area_decomposition volume id id (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) ∅ measurableSet_Icc MeasurableSet.empty
    (fun x _ => (hasFDerivAt_id x).hasFDerivWithinAt)
    (fun x _ => (hasFDerivAt_id x).hasFDerivWithinAt) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (by simp) (fun _ => 1)]
  norm_num [Real.volume_Icc]

end Coelestis.GeneralRelativity
