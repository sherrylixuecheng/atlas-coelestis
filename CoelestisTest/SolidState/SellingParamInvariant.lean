import Coelestis.SolidState.SellingParamInvariant

/-!
# Tests for the invariance of the Selling parameters (SS-11)

* Known answer: the cubic superbase `(-(e₀+e₁+e₂), e₀, e₁, e₂)` of `ℤ³` has Selling parameters
  `1, 1, 1, 0, 0, 0`, so three vanish; through the invariance theorem its Delone move at `(1, 2)`
  (a different superbase, with a different Selling graph) also has exactly three.
* Non-vacuity of the multiset statement on these two distinct obtuse superbases of `ℤ³`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingParamInvariantTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private theorem e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h
  have := inner_e i i
  simp [h] at this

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

/-- Known answer: the cubic superbase has Selling parameters `1, 1, 1, 0, 0, 0`. -/
private theorem cubic_params :
    (Finset.univ.filter fun m => sellingParam cubic m = 0) = {3, 4, 5} := by
  ext m
  fin_cases m <;>
    simp [sellingParam, sbFst, sbSnd, cubic, inner_add_left, inner_e, e_ne_zero]

/-- Known answer through the theorem: the Delone move of the cubic superbase at `(1, 2)` also has
exactly three vanishing Selling parameters. -/
example : (Finset.univ.filter fun m => sellingParam (sellingMove cubic 1 2) m = 0).card = 3 := by
  obtain ⟨h1, h2, _⟩ :=
    obtuse_superbase_not_unique_of_inner_eq_zero stdBasis cubic_isSuperbase cubic_obtuse
      (by decide) cubic_zero
  rw [card_sellingParam_eq_zero_eq stdBasis cubic_isSuperbase cubic_obtuse h1 h2, cubic_params]
  rfl

/-- Non-vacuity: the multiset statement on two distinct obtuse superbases of `ℤ³`. -/
example : Finset.univ.val.map (sellingParam (sellingMove cubic 1 2)) =
    Finset.univ.val.map (sellingParam cubic) := by
  obtain ⟨h1, h2, _⟩ :=
    obtuse_superbase_not_unique_of_inner_eq_zero stdBasis cubic_isSuperbase cubic_obtuse
      (by decide) cubic_zero
  exact sellingParam_multiset_eq stdBasis cubic_isSuperbase cubic_obtuse h1 h2

end Coelestis.SolidState.SellingParamInvariantTest
