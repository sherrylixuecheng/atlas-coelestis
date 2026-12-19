import Coelestis.Electrochemistry.BjerrumCutoff
import Mathlib.Tactic.NormNum

/-! # Bjerrum cutoff checks
For `L=2` the minimum is at unit radius. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real

example : bjerrumRadialWeight 2 1 < bjerrumRadialWeight 2 2 := by
  have h := bjerrum_cutoff_strict_min (L := 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : bjerrumRadialWeight 2 1 = exp 2 := by
  norm_num [bjerrumRadialWeight]

end CoelestisTest.Electrochemistry
