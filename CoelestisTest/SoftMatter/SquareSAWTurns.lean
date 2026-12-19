import Coelestis.SoftMatter.SquareSAWTurns

/-!
# Checks of the square-lattice sliding-turn bound (PS-04)

A five-step walk witnesses a domain with overlapping turn triples. The one-step
count checks the empty turn word, and the sixteen-step bound improves on the
disjoint-block estimate at the same length.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

example : ∃ walk : Fin 5 → Fin 4, IsSAW walk := by
  classical
  have hpos : 0 < sawCount 5 :=
    lt_of_lt_of_le (by decide : 0 < 2 ^ 5) (square_saw_count_two_pow_le 5)
  change 0 < (Finset.univ.filter (fun walk : Fin 5 → Fin 4 => IsSAW walk)).card at hpos
  obtain ⟨walk, hwalk⟩ := Finset.card_pos.mp hpos
  exact ⟨walk, (Finset.mem_filter.mp hwalk).2⟩

example : sawCount (0 + 1) = 4 := sawCount_one

example : sawCount (3 * 5 + 1) < 4 * 25 ^ 5 := by
  have hcount := square_saw_count_sliding_turn_bound 15
  norm_num at hcount ⊢
  omega

end Coelestis.SoftMatter
