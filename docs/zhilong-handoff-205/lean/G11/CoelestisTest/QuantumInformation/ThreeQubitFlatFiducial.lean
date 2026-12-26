import Coelestis.QuantumInformation.ThreeQubitFlatFiducial

/-!
A nonzero Pauli index exists, and the normalized overlap is `1/9`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open AsymptoticMagic

example : ((0, fun _ => 1) : PauliIdx 3) ≠ 0 := by
  intro h
  exact absurd (congrFun (congrArg Prod.snd h) 0) (by decide)

/-- Normalized squared overlap. -/
example {p : PauliIdx 3} (hp : p ≠ 0) :
    Complex.normSq (innerProd flatFiducial (pauliApply p flatFiducial)) / 12 ^ 2 = 1 / 9 := by
  rw [flatFiducial_overlap hp]
  norm_num

end Coelestis.QuantumInformation.Test
