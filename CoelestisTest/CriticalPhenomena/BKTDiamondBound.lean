import Coelestis.CriticalPhenomena.BKTDiamondBound

/-!
# Conditional diamond-boundary estimate tests (supporting module, used by CP-101)

At radius one, take eight boundary values and one comparison value, all equal
to 1/8. This instantiates the assumptions and attains the lower bound.
-/

open scoped BigOperators

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : (∑ _w ∈ (Finset.univ : Finset (Fin 8)), (1 / 8 : ℝ)) = 1 := by
  norm_num

example : ∀ v ∈ ({0} : Finset (Fin 8)), (1 : ℝ) / (8 * (1 : ℝ)) ≤ (1 / 8 : ℝ) := by
  apply bkt_square_lower_of_diamond_sum Finset.univ {0} 1 (fun _ => 1 / 8) (1 / 8)
  · decide
  · decide
  · norm_num
  · intro w hw
    exact le_rfl
  · intro v hv
    exact le_rfl

end Coelestis.CriticalPhenomena
