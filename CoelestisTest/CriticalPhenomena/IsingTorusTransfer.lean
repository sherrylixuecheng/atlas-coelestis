import Coelestis.CriticalPhenomena.IsingTorusTransfer
import Mathlib.Tactic.NormNum

/-! CP-40 checks on a 3 × 3 torus and on the independent-spin partition function. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- A nonzero ferromagnetic coupling on a torus with distinct neighbours. -/
example :
    isingTorusPartition 2 2 1 = Matrix.trace (isingTorusTransfer 2 1 ^ 3) :=
  isingTorusPartition_eq_trace 2 2 1

/-- A 3 × 3 torus has 512 equally weighted spin configurations at zero coupling. -/
example : isingTorusPartition 2 2 0 = 512 := by
  norm_num [isingTorusPartition, Fintype.card_fun]

end Coelestis.CriticalPhenomena
