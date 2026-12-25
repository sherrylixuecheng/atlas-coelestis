import Coelestis.SolidState.SellingDeloneMoves

/-!
# Tests for Delone moves (SS-11)

* The cubic superbase `(-(e₀+e₁+e₂), e₀, e₁, e₂)` has `⟪v₁, v₂⟫ = 0`; its Selling move at
  `(1, 2)` is `(-(e₁+e₂), -e₀, e₁, e₀+e₂)` (known answer), an obtuse superbase of `ℤ³` that is not
  a signed permutation of the cubic one (non-vacuity of the headline theorem).
* Known answer for the uniqueness criterion: the cubic superbase is not unique up to sign and
  permutation, because one of its Selling parameters vanishes.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingDeloneMovesTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private noncomputable def stdBasis : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

private noncomputable def cubic : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-(e 0 + e 1 + e 2), e 0, e 1, e 2]

private theorem cubic_isSuperbase : IsSuperbase (span ℤ (Set.range stdBasis)) cubic := by
  have h : superbaseOfBasis stdBasis = cubic := by
    funext k
    fin_cases k <;> simp [superbaseOfBasis, cubic, stdBasis, e]
  exact h ▸ superbaseOfBasis_isSuperbase stdBasis

private theorem cubic_obtuse : IsObtuseSuperbase cubic := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [cubic, inner_add_left, inner_add_right, inner_e]

private theorem cubic_zero : ⟪cubic 1, cubic 2⟫ = 0 := by
  simp [cubic, inner_e]

/-- Known answer: the Delone move of the cubic superbase at `(1, 2)`. -/
example : sellingMove cubic 1 2 = ![-(e 1 + e 2), -e 0, e 1, e 0 + e 2] := by
  funext k
  fin_cases k <;> simp [sellingMove, cubic] <;> abel

/-- Non-vacuity of the headline theorem on the cubic lattice. -/
example : IsSuperbase (span ℤ (Set.range stdBasis)) (sellingMove cubic 1 2) ∧
    IsObtuseSuperbase (sellingMove cubic 1 2) ∧
    ∀ σ : Equiv.Perm (Fin 4), sellingMove cubic 1 2 ≠ cubic ∘ σ ∧
      sellingMove cubic 1 2 ≠ -(cubic ∘ σ) :=
  obtuse_superbase_not_unique_of_inner_eq_zero stdBasis cubic_isSuperbase cubic_obtuse
    (by decide) cubic_zero

/-- Known answer for the uniqueness criterion: the cubic obtuse superbase is not unique. -/
example : ¬ ∀ w, IsSuperbase (span ℤ (Set.range stdBasis)) w → IsObtuseSuperbase w →
    ∃ σ : Equiv.Perm (Fin 4), w = cubic ∘ σ ∨ w = -(cubic ∘ σ) := by
  rw [obtuse_superbase_unique_iff stdBasis cubic_isSuperbase cubic_obtuse]
  intro h
  exact h 1 2 (by decide) cubic_zero

end Coelestis.SolidState.SellingDeloneMovesTest
