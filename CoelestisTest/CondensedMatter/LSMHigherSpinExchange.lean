import Coelestis.CondensedMatter.LSMHigherSpinExchange

/-! CD-09 · A single ladder transfer between two spin-3/2 sites. -/

set_option autoImplicit false

namespace CoelestisTest.CondensedMatter
open Coelestis.CondensedMatter

example :
    (-1 : ℂ) ^ lsmSpinTwistExponent (n := 1) (q := 3) ![0, 2] =
    (-1 : ℂ) * (-1 : ℂ) ^ lsmSpinTwistExponent (n := 1) (q := 3) ![1, 1] := by
  apply lsm_ladder_transfer_twist_phase (-1) (by norm_num) (0 : Fin 2) (1 : Fin 2)
  · decide
  · exact Or.inl rfl
  · decide
  · decide
  · intro k h₀ h₁
    fin_cases k <;> contradiction

example : lsmSpinTwistExponent (n := 1) (q := 3) ![0, 2] = 2 := by
  decide

end CoelestisTest.CondensedMatter
