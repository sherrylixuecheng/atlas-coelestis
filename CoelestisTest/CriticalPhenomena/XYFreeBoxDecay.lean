import Coelestis.CriticalPhenomena.XYFreeBoxDecay

open Coelestis.CriticalPhenomena Coelestis.CriticalPhenomena.XYFourier

example : |FreeXY.freeCorrelation (1/8) (0,0) (3,-2)| ≤ 1/8 := by
  have h := free_high_temperature_decay (β := 1/8) (by norm_num) (0,0) (3,-2)
  norm_num [planarXYRadius] at h ⊢
  exact h

example : |planarXYCorrelation 1 0 (0,0) (1,0)| ≤ 0 := by
  have h := box_decay (n := 1) (x := (0,0)) (y := (1,0))
    (by norm_num [planarXYBox]) (by norm_num [planarXYBox]) (β := 0) le_rfl
  norm_num [planarXYRadius] at h
  simp [h]
