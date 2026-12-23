import Coelestis.SoftMatter.SquareSAWBlocks

/-!
# Checks of the square-lattice turn-block bound (PS-58)

Known answers for the turn encoding: a left turn from the west step is the south
step, the right turn is the north step, and decoding inverts encoding for every
direction and turn code. A four-step self-avoiding walk (obtained from the lower
count bound) is fed to the three-equal-turns exclusion, and the block count bound
gives a strict improvement over `3 ^ 13` at length thirteen.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

/-- Known answers: west (0) turns left to south (2) and right to north (3). -/
example : turnLeft 0 = 2 ∧ turnStep 0 1 = 2 ∧ turnStep 0 2 = 3 ∧ turnStep 0 0 = 0 := by
  decide

/-- Decoding inverts encoding for every direction and turn. -/
example : ∀ (d : Fin 4) (t : Fin 3), turnCode d (turnStep d t) = t := by decide

/-- Known answer: the two-step walk west then south has a single left turn. -/
example : turnAt (mkWalk 0 2) 0 = 1 := by decide

/-- Non-vacuity: a concrete four-step walk satisfies the hypotheses of the
three-equal-turns exclusion, so its three turns are never all left turns. -/
example : ∃ walk : Fin (3 + 1) → Fin 4, IsSAW walk ∧
    ¬ (turnAt walk ⟨0, by omega⟩ = 1 ∧ turnAt walk ⟨0 + 1, by omega⟩ = 1 ∧
      turnAt walk ⟨0 + 2, by omega⟩ = 1) := by
  classical
  have hpos : 0 < sawCount 4 :=
    lt_of_lt_of_le (by decide : 0 < 2 ^ 4) (square_saw_count_two_pow_le 4)
  change 0 < (Finset.univ.filter (fun walk : Fin 4 → Fin 4 => IsSAW walk)).card at hpos
  obtain ⟨walk, hwalk⟩ := Finset.card_pos.mp hpos
  have hsaw : IsSAW walk := (Finset.mem_filter.mp hwalk).2
  exact ⟨walk, hsaw, square_saw_no_three_equal_turns hsaw 0 (by omega) 1 (Or.inl rfl)⟩

/-- At `k = 0` the bound is attained by the one-step count. -/
example : sawCount (3 * 0 + 1) = 4 * 25 ^ 0 := sawCount_one

example : sawCount 13 < 3 ^ 13 := by
  calc
    sawCount 13 ≤ 4 * 25 ^ 4 := square_saw_count_le_four_mul_twenty_five_pow 4
    _ < 3 ^ 13 := by norm_num

end Coelestis.SoftMatter
