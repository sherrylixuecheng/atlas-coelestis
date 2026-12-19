import Coelestis.SoftMatter.SquareSAWBlocks

/-!
# Checks of the square-lattice turn-block bound (PS-04)

A four-step walk witnesses a full block of three relative turns. The count bound
agrees with the one-step count and at length thirteen gives a strict improvement
over the count threshold required for the connective constant to be three.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

example : ∃ walk : Fin 4 → Fin 4, IsSAW walk := by
  classical
  have hpos : 0 < sawCount 4 :=
    lt_of_lt_of_le (by decide : 0 < 2 ^ 4) (square_saw_count_two_pow_le 4)
  change 0 < (Finset.univ.filter (fun walk : Fin 4 → Fin 4 => IsSAW walk)).card at hpos
  obtain ⟨walk, hwalk⟩ := Finset.card_pos.mp hpos
  exact ⟨walk, (Finset.mem_filter.mp hwalk).2⟩

example : sawCount (3 * 0 + 1) = 4 * 25 ^ 0 := sawCount_one

example : sawCount 13 < 3 ^ 13 := by
  calc
    sawCount 13 ≤ 4 * 25 ^ 4 := square_saw_count_le_four_mul_twenty_five_pow 4
    _ < 3 ^ 13 := by norm_num

end Coelestis.SoftMatter
