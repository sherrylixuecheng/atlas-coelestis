import Coelestis.CondensedMatter.LSMOrthogonality

/-! # Finite LSM twist state orthogonality tests (toward CD-09) -/

set_option autoImplicit false

open Coelestis.CondensedMatter

example : lsmShift (![true, false] : Fin 2 → Bool) = ![false, true] := by
  funext i
  fin_cases i <;> rfl

example : lsmTwistPhase (-1) (![false, true] : Fin 2 → Bool) = -1 := by
  unfold lsmTwistPhase
  have h : (∑ i : Fin 2, i.val * (if ![false, true] i then 1 else 0)) = 1 := by decide
  rw [h, pow_one]

example : ((-1 : ℂ) ^ (1 + 1 : ℕ) = 1) ∧
    (-1 : ℂ) ^ lsmOccupation (![true, false] : Fin 2 → Bool) = -1 := by
  have h : lsmOccupation (![true, false] : Fin 2 → Bool) = 1 := by decide
  rw [h, pow_one]
  norm_num
