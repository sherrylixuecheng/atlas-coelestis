import CoelestisStatements.SolidState.PrimitiveOrthorhombicHolohedry
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# SS-11 · Integral Gram isometries of a primitive tetragonal lattice

The primitive basis has Gram diagonal `(A, A, C)`, where `A` and `C` are
the positive squared basal and axial lengths. Assume `A ≠ C`, allowing
both axial aspect ratios. If the axial direction is longer, the two
shortest basis columns cannot acquire axial components. If it is shorter,
the axial basis column must be a signed axial vector, and orthogonality
again separates the basal plane. The remaining integral unit columns are
signed basal basis vectors with distinct axes.

The stabilizer consists of the optional basal swap and three independent
signs, so every stabilizer matrix is unimodular and there are sixteen.
These are statements about the primitive integral basis and concern
neither centered tetragonal cells nor exhaustive Bravais classification.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Integer sign encoded by one Boolean. -/
def tetragonalAxisSign (b : Bool) : ℤ := if b then -1 else 1

/-- Optional interchange of the basal axes and independent column signs. -/
def primitiveTetragonalMatrix (p : Bool × (Fin 3 → Bool)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  if p.1 then
    !![0, tetragonalAxisSign (p.2 1), 0;
      tetragonalAxisSign (p.2 0), 0, 0; 0, 0, tetragonalAxisSign (p.2 2)]
  else
    !![tetragonalAxisSign (p.2 0), 0, 0;
      0, tetragonalAxisSign (p.2 1), 0; 0, 0, tetragonalAxisSign (p.2 2)]

/-- Column Gram equations in the primitive tetragonal integral basis. -/
def primitiveTetragonalPreservesGram (A C : ℝ) (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  ∀ i j, orthorhombicGram ![A, A, C] (fun k => M k i) (fun k => M k j) =
    if i = j then (![A, A, C] : Fin 3 → ℝ) i else 0

/-- Exact stabilizer for both choices of the shorter direction. -/
theorem primitive_tetragonal_gram_stabilizer (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    primitiveTetragonalPreservesGram A C M ↔
      ∃ p : Bool × (Fin 3 → Bool), M = primitiveTetragonalMatrix p := by
  sorry

/-- Gram-preserving integer matrices act invertibly on the integral lattice. -/
theorem primitive_tetragonal_gram_unimodular (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM : primitiveTetragonalPreservesGram A C M) :
    IsUnit M.det := by
  sorry

/-- The primitive tetragonal integral Gram stabilizer has order sixteen. -/
theorem primitive_tetragonal_gram_stabilizer_card (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (hAC : A ≠ C) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // primitiveTetragonalPreservesGram A C M} = 16 := by
  sorry

end Coelestis.SolidState
