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
