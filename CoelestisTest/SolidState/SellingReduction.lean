import Coelestis.SolidState.SellingReduction

/-!
# Tests for Selling reduction (SS-31)

* The cubic lattice `ℤ³` with its standard superbase `(-(e₀+e₁+e₂), e₀, e₁, e₂)`: it is a
  superbase of the lattice spanned by the standard basis, and it is obtuse.
* A non-obtuse superbase of the same lattice, `(e₀+e₁+e₂, e₀, -(e₀+e₂), -(e₀+e₁))`, which a single
  Selling step at the pair `(0, 1)` turns into the cubic superbase.
* Known answer for the norm-sum identity: `6 = 8 - 2 · 1`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingReductionTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

/-- Standard unit vectors of `ℝ³`. -/
private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

/-- The standard basis of `ℝ³`, spanning the cubic lattice `ℤ³`. -/
private noncomputable def stdBasis : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis

/-- The standard superbase of the cubic lattice. -/
private noncomputable def cubic : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-(e 0 + e 1 + e 2), e 0, e 1, e 2]

/-- A non-obtuse superbase of the cubic lattice. -/
private noncomputable def skew : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![e 0 + e 1 + e 2, e 0, -(e 0 + e 2), -(e 0 + e 1)]

private theorem superbaseOfBasis_std : superbaseOfBasis stdBasis = cubic := by
  funext k
  fin_cases k <;> simp [superbaseOfBasis, cubic, stdBasis, e]

/-- Non-vacuity: the cubic superbase is a superbase of `ℤ³`. -/
private theorem cubic_isSuperbase : IsSuperbase (span ℤ (Set.range stdBasis)) cubic :=
  superbaseOfBasis_std ▸ superbaseOfBasis_isSuperbase stdBasis

/-- The standard cubic superbase is obtuse. -/
private theorem cubic_obtuse : IsObtuseSuperbase cubic := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [cubic, inner_add_left, inner_add_right, inner_e]

/-- The skew superbase is the Selling move of the cubic one, hence a superbase of `ℤ³`. -/
private theorem skew_eq_sellingMove : skew = sellingMove cubic 0 1 := by
  funext k
  fin_cases k <;> simp [skew, cubic, sellingMove]
  abel

private theorem skew_isSuperbase : IsSuperbase (span ℤ (Set.range stdBasis)) skew :=
  skew_eq_sellingMove ▸ cubic_isSuperbase.sellingMove (by decide)

private theorem inner_skew_01 : ⟪skew 0, skew 1⟫ = 1 := by
  simp [skew, inner_add_left, inner_e, norm_e]

/-- The skew superbase is not obtuse. -/
private theorem skew_not_obtuse : ¬ IsObtuseSuperbase skew := by
  intro h
  have := h 0 1 (by decide)
  rw [inner_skew_01] at this
  norm_num at this

/-- One Selling step turns the skew superbase into the obtuse cubic superbase. -/
private theorem skew_sellingStep : SellingStep skew cubic := by
  refine ⟨0, 1, by decide, by rw [inner_skew_01]; norm_num, ?_⟩
  funext k
  fin_cases k <;> simp [skew, cubic, sellingMove] <;> abel

private theorem normSum_cubic : superbaseNormSum cubic = 6 := by
  simp [superbaseNormSum, Fin.sum_univ_four, cubic, norm_add_sq_real, inner_add_right, inner_e,
    norm_e]
  norm_num

private theorem normSum_skew : superbaseNormSum skew = 8 := by
  simp [superbaseNormSum, Fin.sum_univ_four, skew, norm_add_sq_real, inner_add_left, inner_e,
    norm_e]
  norm_num

/-- Known answer for the norm-sum identity: `6 = 8 - 2 · ⟪skew 0, skew 1⟫ = 8 - 2`. -/
example : superbaseNormSum (sellingMove skew 0 1) = 6 := by
  rw [superbaseNormSum_sellingMove skew skew_isSuperbase.1 (by decide), normSum_skew,
    inner_skew_01]
  norm_num

/-- The headline theorem applies to the cubic lattice. -/
example : ∃ w, Relation.ReflTransGen SellingStep (superbaseOfBasis stdBasis) w ∧
    IsSuperbase (span ℤ (Set.range stdBasis)) w ∧ IsObtuseSuperbase w :=
  selling_reduction stdBasis

end Coelestis.SolidState.SellingReductionTest
