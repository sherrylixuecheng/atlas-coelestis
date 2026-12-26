import Coelestis.QuantumFoundations.MassWeightedCoulomb
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # QM-15: two particles with mass weights 1 and 2. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations QM.Schrodinger

example (x : Space (2 * 3)) :
    (massPairTerm (N := 2) (i := 0) (j := 1) (by decide) (a := 1) (b := 2) one_pos two_pos 3).toFun
      x = 3 / ‖(1 : ℝ) • pos (N := 2) 0 x - (2 : ℝ) • pos (N := 2) 1 x‖ :=
  massPairTerm_toFun _ _ _ _ _

/-- The scale is `1² + 2² = 5`. -/
example : (massPairTerm (N := 2) (i := 0) (j := 1) (by decide) (a := 1) (b := 2)
    one_pos two_pos 3).scale = 5 := by
  norm_num [massPairTerm]

end CoelestisTest.QuantumFoundations
