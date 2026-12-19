import Coelestis.SolidState.CrystallographicResidueTest

namespace Coelestis.SolidState

private def shiftNum (g : Multiplicative (ZMod 2)) (_ : Fin 1) : ℤ := if g = 1 then 0 else 1
private def trivialAction (_ : Multiplicative (ZMod 2)) (_ _ : Fin 1) : ℤ := 1
private def halfTranslation : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

example : ∃ z : ℤ, (shiftNum halfTranslation 0 : ℚ) / (2 : ℤ) +
    (∑ j, (trivialAction halfTranslation 0 j : ℚ) * ((shiftNum halfTranslation j : ℚ) / (2 : ℤ))) -
      (shiftNum (halfTranslation * halfTranslation) 0 : ℚ) / (2 : ℤ) = z :=
  (space_group_residue_integral_iff trivialAction shiftNum 2 (by decide) halfTranslation halfTranslation 0).mpr
    (by decide)

example : ¬ (3 : ℤ) ∣ shiftNum halfTranslation 0 + (∑ j, trivialAction halfTranslation 0 j * shiftNum halfTranslation j) -
    shiftNum (halfTranslation * halfTranslation) 0 := by decide

end Coelestis.SolidState
