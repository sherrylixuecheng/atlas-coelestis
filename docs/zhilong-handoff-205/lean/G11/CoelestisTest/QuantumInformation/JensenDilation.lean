import Coelestis.QuantumInformation.JensenDilation

/-!
The isometry hypothesis holds for the identity, and the corner formula gives the compressed
matrix.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix

/-- For the identity isometry the dilation is the exchange of the two summands. -/
example : jensenDilation (1 : Matrix (Fin 1) (Fin 1) ℂ) = fromBlocks 0 1 1 0 := by
  simp [jensenDilation]

/-- The identity is an isometry, so its dilation squares to one. -/
example : jensenDilation (1 : Matrix (Fin 2) (Fin 2) ℂ) * jensenDilation 1 = 1 :=
  jensenDilation_mul_self (by simp)

end Coelestis.QuantumInformation.Test
