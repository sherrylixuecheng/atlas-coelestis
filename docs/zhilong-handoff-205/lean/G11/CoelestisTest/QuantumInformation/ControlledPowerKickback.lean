import Coelestis.QuantumInformation.ControlledPowerKickback

/-!
The eigenvector hypothesis holds for a diagonal gate; a one-bit register receives the phase once.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix

/-- With an empty register the controlled power is the identity. -/
example (U : Matrix (Fin 2) (Fin 2) ℂ) : controlledStages U 0 0 = 1 := rfl

/-- Joint output for the scalar gate `-1` and a one-bit register. -/
example (amp : Fin (2 ^ 1) → ℂ) :
    controlledPower ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 *ᵥ
        (fun q => (1 : Fin 1 → ℂ) q.1 * amp q.2) =
      fun q => (1 : Fin 1 → ℂ) q.1 * ((-1) ^ (q.2 : ℕ) * amp q.2) :=
  controlledPower_kickback (by rw [Matrix.smul_mulVec, Matrix.one_mulVec]) amp

end Coelestis.QuantumInformation.Test
