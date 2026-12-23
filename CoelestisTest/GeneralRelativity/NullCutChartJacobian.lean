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


/-- Non-identity charts: `old x = 2x` (Jacobian `2`) and `new x = x + 5` (Jacobian `1`) on
`A = B = [0, 1]`, with disjoint images `[0, 2]` and `[5, 6]`. Known answer: total area
`2·1 + 1·1 = 3`. -/
example :
    (∫⁻ x in ((fun x : ℝ => (2 : ℝ) • x) '' Icc 0 1 ∪ (fun x : ℝ => x + 5) '' Icc 0 1),
      (1 : ℝ≥0∞)) = 3 := by
  rw [null_cut_chart_area_decomposition volume (fun x : ℝ => (2 : ℝ) • x) (fun x : ℝ => x + 5)
    (fun _ => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    (Icc 0 1) (Icc 0 1) measurableSet_Icc measurableSet_Icc
    (fun x _ => ((hasFDerivAt_id x).const_smul (2 : ℝ)).hasFDerivWithinAt)
    (fun x _ => ((hasFDerivAt_id x).add_const 5).hasFDerivWithinAt)
    (fun x _ y _ h => by simpa using h) (fun x _ y _ h => by simpa using h)
    ?_ (fun _ => 1)]
  · simp [Real.volume_Icc]
    norm_num
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    simp only [smul_eq_mul] at hxy
    linarith [hx.2, hy.1]

end Coelestis.GeneralRelativity
