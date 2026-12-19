import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# SY-20 · Cubic symmetry of the diagonal and off-diagonal d orbitals

Represent quadratic harmonics as real symmetric trace-free 3×3 matrices.
Every signed permutation of the cubic axes preserves both the diagonal
trace-free subspace and the off-diagonal subspace. These are the
two- and three-dimensional orbital sectors underlying the cubic-field
splitting. No energetic order or group irreducibility is assumed.
-/
namespace Coelestis.Symmetry

open Matrix Finset

/-- Action of a signed permutation of the three cubic axes on a quadratic form. -/
def cubicQuadrupole (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ s i * s j * A (p i) (p j)

/-- The diagonal trace-free and zero-diagonal quadratic harmonics are invariant
under cubic signed permutations. -/
theorem cubic_quadrupole_invariants (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1) (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsSymm) :
    (cubicQuadrupole p s A).IsSymm ∧
    (∑ i, cubicQuadrupole p s A i i) = ∑ i, A i i ∧
    ((∀ i j, i ≠ j → A i j = 0) → ∀ i j, i ≠ j → cubicQuadrupole p s A i j = 0) ∧
    ((∀ i, A i i = 0) → ∀ i, cubicQuadrupole p s A i i = 0) := by
  sorry

end Coelestis.Symmetry
