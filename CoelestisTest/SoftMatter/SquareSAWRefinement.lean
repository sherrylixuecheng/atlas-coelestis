import Coelestis.SoftMatter.SquareSAWRefinement

/-!
# Short-walk checks for the square-lattice refinement (PS-04)

A right-angle walk witnesses the self-avoidance hypothesis. The counting bound
agrees with the exact counts at lengths one and two.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

example : IsSAW (mkWalk 1 3) ∧ (mkWalk 1 3) 1 ≠ flipStep ((mkWalk 1 3) 0) := by
  have hwalk : IsSAW (mkWalk 1 3) := by
    rw [isSAW_two_iff, mkWalk_zero, mkWalk_one]
    decide
  exact ⟨hwalk, square_saw_no_immediate_reversal hwalk (0 : Fin 1)⟩

example : sawCount (0 + 1) = 4 * 3 ^ 0 := sawCount_one

example : sawCount (1 + 1) = 4 * 3 ^ 1 := sawCount_two

end Coelestis.SoftMatter
