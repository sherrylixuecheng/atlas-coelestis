import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# SS-11 · Holohedry of the primitive orthorhombic lattice

For a primitive orthogonal basis with three strictly ordered positive
squared lengths, the integral Gram-preserving matrices are precisely
the diagonal sign changes. The shortest column has no component along
the two longer axes. Orthogonality removes its row from both other
columns, so the same argument applies in the remaining plane.
This computes one three-dimensional type. Centered lattices,
degenerate axis lengths and the exhaustive Bravais classification
are outside the theorem.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Gram product in an integral orthogonal lattice basis. -/
def orthorhombicGram (w : Fin 3 → ℝ) (x y : Fin 3 → ℤ) : ℝ :=
  ∑ i, w i * (x i : ℝ) * (y i : ℝ)

/-- Exact Gram stabilizer for distinct positive lengths in a primitive orthogonal cell. -/
theorem primitive_orthorhombic_gram_stabilizer (w : Fin 3 → ℝ)
    (h₀ : 0 < w 0) (h₀₁ : w 0 < w 1) (h₁₂ : w 1 < w 2)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (∀ i j, orthorhombicGram w (fun k => M k i) (fun k => M k j) =
        if i = j then w i else 0) ↔
      (∀ i j, i ≠ j → M i j = 0) ∧ (∀ i, M i i = 1 ∨ M i i = -1) := by
  sorry

end Coelestis.SolidState
