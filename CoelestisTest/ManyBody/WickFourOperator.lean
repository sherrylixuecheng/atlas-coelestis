import Coelestis.ManyBody.WickFourOperator

/-! # Two-mode Wick contractions distinguish matching and unmatched labels. -/
namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody

example : wickContraction (0 : Fin 2) 1 = 0 := by simp [wickContraction]

example : ann (0 : Fin 2) * ann 1 * cre 1 * cre 0 =
    cre 1 * cre 0 * ann 0 * ann 1 + ann 0 * cre 0 - cre 1 * ann 1 := by
  simpa [wickContraction] using wick_four_normal_order (0 : Fin 2) 1 1 0

end CoelestisTest.ManyBody
