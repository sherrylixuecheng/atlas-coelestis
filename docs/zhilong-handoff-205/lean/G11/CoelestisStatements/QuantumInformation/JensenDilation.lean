import Mathlib.Data.Matrix.Block

import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Data.Complex.Basic

import Mathlib.Tactic

/-!
# QI-18 · The self-adjoint unitary dilation behind Jensen's operator inequality

For a rectangular complex matrix `a` with `aᴴ a = 1`, the block matrix
`W = [[1 - a aᴴ, a], [aᴴ, 0]]` is Hermitian and squares to one, and the lower-right corner of
`W (X ⊕ C) W` is `aᴴ X a` for every `C`. Averaging with the conjugate by `1 ⊕ (-1)` removes the
off-diagonal blocks. Taking `X` block diagonal and `a` the column of `a₁, …, aₙ` turns operator
convexity on any interval into `f (Σ aᵢᴴ xᵢ aᵢ) ≤ Σ aᵢᴴ f(xᵢ) aᵢ` whenever `Σ aᵢᴴ aᵢ = 1`,
without a condition on `f 0`.

Only the matrix identities are formalized; the functional-calculus step is in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open Matrix

variable {k h : Type*} [Fintype k] [DecidableEq k] [Fintype h] [DecidableEq h]

/-- The dilation of an isometry `a`. -/
noncomputable def jensenDilation (a : Matrix k h ℂ) : Matrix (k ⊕ h) (k ⊕ h) ℂ :=
  fromBlocks (1 - a * aᴴ) a aᴴ 0

/-- The reflection `1 ⊕ (-1)`. -/
noncomputable def cornerReflection (k h : Type*) [DecidableEq k] [DecidableEq h] :
    Matrix (k ⊕ h) (k ⊕ h) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The dilation is Hermitian. -/
theorem jensenDilation_conjTranspose (a : Matrix k h ℂ) :
    (jensenDilation a)ᴴ = jensenDilation a := by
  sorry

/-- The dilation of an isometry squares to one. -/
theorem jensenDilation_mul_self {a : Matrix k h ℂ} (hIso : aᴴ * a = 1) :
    jensenDilation a * jensenDilation a = 1 := by
  sorry

/-- The lower-right corner of the dilated block diagonal matrix. -/
theorem jensenDilation_corner (a : Matrix k h ℂ) (X : Matrix k k ℂ) (C : Matrix h h ℂ) :
    (jensenDilation a * fromBlocks X 0 0 C * jensenDilation a).toBlocks₂₂ = aᴴ * X * a := by
  sorry

/-- Averaging with the reflected matrix deletes the off-diagonal blocks. -/
theorem corner_pinching (A : Matrix k k ℂ) (B : Matrix k h ℂ) (C : Matrix h k ℂ)
    (D : Matrix h h ℂ) :
    (2⁻¹ : ℂ) • (fromBlocks A B C D +
      cornerReflection k h * fromBlocks A B C D * cornerReflection k h) = fromBlocks A 0 0 D := by
  sorry

end Coelestis.QuantumInformation
