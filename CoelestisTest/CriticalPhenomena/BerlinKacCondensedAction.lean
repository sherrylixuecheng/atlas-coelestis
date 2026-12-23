import Coelestis.CriticalPhenomena.BerlinKacCondensedAction

open Coelestis.CriticalPhenomena MeasureTheory

example : Real.log 2 - Real.log 1 ≤ 1 := by
  simpa using berlinKac_log_tangent (a := 2) (b := 1) (c := 1)
    (by norm_num) one_pos (by norm_num)

example : BKCells (Measure.dirac (0:ℝ)) (fun _ => ()) := by
  constructor
  · intro f; exact integrable_const _
  · intro f; simp

example : berlinKacResolvent (fun _ : Unit => 0) 1 = 1 := by
  simp [berlinKacResolvent]

/-- The one-cell partition of the Dirac measure. -/
private lemma diracCells : BKCells (Measure.dirac (0 : ℝ)) (fun _ => ()) := by
  constructor
  · intro f; exact integrable_const _
  · intro f; simp

/-- Joint witness of the condensed-action hypotheses: Dirac measure, one cell, symbol `g ≡ 1`,
gap `0`, `β = 1`, saddle `m = 1` (`1/m = 1 · β`), mesh error `ε = 1`. The bound
`|β m − log m + ∫ log g| ≤ β ε` reads `|1 − 0 + 0| ≤ 1` and is attained. -/
example : |berlinKacSaddleAction (fun _ : Unit => (0 : ℝ)) 1 1 / (Fintype.card Unit : ℝ) +
    (∫ x, Real.log ((fun _ : ℝ => (1 : ℝ)) x) ∂(Measure.dirac (0 : ℝ)))| ≤ 1 * 1 ∧
    berlinKacSaddleAction (fun _ : Unit => (0 : ℝ)) 1 1 / (Fintype.card Unit : ℝ) +
      (∫ x, Real.log ((fun _ : ℝ => (1 : ℝ)) x) ∂(Measure.dirac (0 : ℝ))) = 1 := by
  refine ⟨berlinKac_condensed_action_bound (μ := Measure.dirac (0 : ℝ)) (fun _ => 1)
    (fun _ : Unit => 0) (fun _ => ()) 1 1 1 diracCells
    (Filter.Eventually.of_forall fun _ => one_pos) (by simp) (by simp) (by simp)
    one_pos zero_le_one (fun _ => le_rfl) (by simp [berlinKacResolvent])
    (Filter.Eventually.of_forall fun _ => by norm_num), ?_⟩
  simp [berlinKacSaddleAction]
