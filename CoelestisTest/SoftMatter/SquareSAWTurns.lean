import Coelestis.SoftMatter.SquareSAWTurns

/-!
# Checks of the square-lattice sliding-turn bound (PS-60)

The turn-word automaton is private to the proof module, so the known answers go
through the public count: the exact two-step count `sawCount 2 = 12` is checked
against the sliding-turn bound at `n = 1`, and the bound at `n = 1` alone already
forces `sawCount 2 ≤ 16`. A five-step walk witnesses that the counted set is
nonempty, and the sixteen-step bound improves on the disjoint-block estimate.
The connective-constant statement is applied to read off `μ < 3`.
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

/-- Known answer at `n = 0`: `17 * 4 = 68 ≤ 100`. -/
example : 17 * 25 ^ 0 * sawCount (0 + 1) = 68 := by
  norm_num [sawCount_one]

/-- Known answer at `n = 1`: the exact count `12` satisfies `17 * 25 * 12 ≤ 7100`. -/
example : 17 * 25 ^ 1 * sawCount (1 + 1) ≤ 100 * 71 ^ 1 ∧ sawCount 2 = 12 :=
  ⟨square_saw_count_sliding_turn_bound 1, sawCount_two⟩

/-- The bound at `n = 1` alone gives `sawCount 2 ≤ 16`. -/
example : sawCount 2 ≤ 16 := by
  have hcount := square_saw_count_sliding_turn_bound 1
  norm_num at hcount
  omega

example : sawCount (3 * 5 + 1) < 4 * 25 ^ 5 := by
  have hcount := square_saw_count_sliding_turn_bound 15
  norm_num at hcount ⊢
  omega

/-- The growth constant supplied by the theorem lies strictly below 3. -/
example : ∃ μ : ℝ, 2 ≤ μ ∧ μ < 3 := by
  obtain ⟨μ, hlow, hup, _, _⟩ :=
    square_saw_connective_constant_le_seventy_one_div_twenty_five
  exact ⟨μ, hlow, by linarith⟩

end Coelestis.SoftMatter
