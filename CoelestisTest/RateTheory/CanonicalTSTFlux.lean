import Coelestis.RateTheory.CanonicalTSTFlux

/-! # Canonical flux checks
An activation partition ratio of one gives the bare thermal frequency. -/
namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

example : canonicalTSTFlux (1 / 2) 4 1 1 =
    Stoodfast.Chemistry.eyringRate 1 4 1 2 0 0 := by
  simpa using (canonicalTSTFlux_eq_eyringRate
    (kB := 1) (T := 2) (h := 4) (R := 1) (dH := 0) (dS := 0) (Qts := 1) (QR := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp))

example : canonicalTSTFlux (1 / 2) 4 1 1 = 1 / 2 := by
  rw [canonicalTSTFlux_eq (by norm_num)]
  norm_num

end CoelestisTest.RateTheory
