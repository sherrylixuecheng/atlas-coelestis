import Coelestis.QuantumInformation.BellDiagonalSeparability

/-!
The singlet fails the octahedron condition; the maximally mixed state satisfies every hypothesis.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open Matrix
open scoped ComplexOrder Kronecker

/-- The singlet correlation vector lies outside the octahedron. -/
example : ¬ ∑ i, |(![-1, -1, -1] : Fin 3 → ℝ) i| ≤ 1 := by
  norm_num [Fin.sum_univ_three]

/-- The maximally mixed state is the origin. -/
example : bellDiagonal 0 = (4⁻¹ : ℂ) •
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [bellDiagonal]

end Coelestis.QuantumInformation.Test
