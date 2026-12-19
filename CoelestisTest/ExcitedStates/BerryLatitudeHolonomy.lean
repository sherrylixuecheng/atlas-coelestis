import Coelestis.ExcitedStates.BerryLatitudeHolonomy

open Coelestis.ExcitedStates

open MeasureTheory

example : berryLatitudeComponent 1 (2 * Real.pi) = berryLatitudeComponent 1 0 :=
  (berry_latitude_holonomy (c := 0) (s := 1) (by norm_num)).2.1

example : berryLatitudeComponent 1 0 = 1 := by simp [berryLatitudeComponent]
