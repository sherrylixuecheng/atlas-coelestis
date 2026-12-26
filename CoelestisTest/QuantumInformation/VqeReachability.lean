import Coelestis.QuantumInformation.VqeReachability

/-!
The spectral-bound hypothesis holds for `diag(0, 1)` with ground value zero, and the constant
excited ansatz does not attain it.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix
open scoped ComplexOrder

/-- The constant excited-state ansatz never reaches a ground eigenvector. -/
example : ¬ ∃ _ : Unit, diagonal ![(0 : ℂ), 1] *ᵥ ![0, 1] = ((0 : ℝ) : ℂ) • ![(0 : ℂ), 1] := by
  rintro ⟨-, h⟩
  have h1 := congrFun h 1
  simp [Matrix.mulVec_diagonal] at h1

end Coelestis.QuantumInformation.Test
