import Coelestis.Electrochemistry.DeLevieLine
import Mathlib.Tactic.NormNum

/-! # Closed-end transmission-line checks
Positive unit line constants give a regular input impedance. -/
namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Complex

private theorem sinh_one_ne_zero : Complex.sinh 1 ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sinh]
  exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr one_ne_zero)

example : deLevieCurrent 1 1 1 1 0 ≠ 0 := by
  exact (deLevie_closed_end_impedance (A := 1) (q := 1) (R := 1) (Y := 1) (L := 1)
    one_ne_zero one_ne_zero one_ne_zero (by simp) (by simpa using sinh_one_ne_zero)).2.2.1

example : deLevieVoltage 1 1 1 1 = 1 := by
  simp [deLevieVoltage]

end CoelestisTest.Electrochemistry
