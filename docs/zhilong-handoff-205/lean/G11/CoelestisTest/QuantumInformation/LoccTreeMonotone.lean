import Coelestis.QuantumInformation.LoccTreeMonotone

/-!
The trivial protocol, and a one-outcome measurement by Alice.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix
open scoped Matrix.Norms.L2Operator

/-- The trivial protocol leaves the value unchanged. -/
example (f : Matrix (Fin 2) (Fin 2) ℂ → ℝ) (Ψ : Matrix (Fin 2) (Fin 2) ℂ) :
    (LOCCTree.leaf : LOCCTree (Fin 2) (Fin 2)).leafSum f Ψ = f Ψ := rfl

/-- A complete measurement with one outcome is an admissible node. -/
example (Ψ : Matrix (Fin 2) (Fin 2) ℂ) :
    (LOCCTree.alice (k := 1) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (by simp)
      (fun _ => LOCCTree.leaf)).leafSum (fun Φ => ‖Φ‖ ^ 2) Ψ = ‖Ψ‖ ^ 2 := by
  simp [LOCCTree.leafSum]

end Coelestis.QuantumInformation.Test
