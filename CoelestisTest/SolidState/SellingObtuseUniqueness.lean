import Coelestis.SolidState.SellingObtuseUniqueness

/-!
# Tests for the uniqueness of obtuse superbases (SS-11)

* A lattice with six positive Selling parameters: the tetrahedral superbase
  `t = ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))` of the lattice spanned by its last three
  vectors; all off-diagonal inner products are `-1`. It witnesses the hypotheses of the uniqueness
  and holohedry theorems (with `w = t` and `f = id`).
* Known answers: the Selling parameter of the cubic superbase at the pair `01` is `1`; the vector
  with Selling coordinates `(0,1,1,0)` in the cubic superbase is `e₀ + e₁`, of norm squared `2`,
  which the Gram identity reproduces as `p₀₂ + p₀₃ = 1 + 1`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingObtuseUniquenessTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

private noncomputable def e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 3) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

private theorem norm_sq_e (i : Fin 3) : ‖e i‖ ^ 2 = 1 := by
  rw [norm_e, one_pow]

private noncomputable def idIso : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometry.id

private noncomputable def cubic : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-(e 0 + e 1 + e 2), e 0, e 1, e 2]

private theorem cubic_sum : ∑ i, cubic i = 0 := by
  simp [cubic, Fin.sum_univ_four]
  abel

/-- Known answer: the cubic Selling parameter on the pair `01`. -/
example : sellingParam cubic 0 = 1 := by
  simp [sellingParam, sbFst, sbSnd, cubic, inner_add_left, inner_e, norm_sq_e]

/-- Known answer: the Gram identity on `e₀ + e₁ = sellingComb cubic (0,1,1,0)`. -/
example : ⟪sellingComb cubic ![0, 1, 1, 0], sellingComb cubic ![0, 1, 1, 0]⟫ = 2 := by
  rw [inner_sellingComb cubic_sum]
  simp [Fin.sum_univ_six, sellingParam, coordDiff, sbFst, sbSnd, cubic, inner_add_left,
    inner_e, norm_sq_e]
  norm_num

/-- The tetrahedral superbase. -/
private noncomputable def t : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![e 0 + e 1 + e 2, e 0 - e 1 - e 2, -e 0 + e 1 - e 2, -e 0 - e 1 + e 2]

private theorem inner_t (i j : Fin 4) : ⟪t i, t j⟫ = if i = j then 3 else -1 := by
  fin_cases i <;> fin_cases j <;>
    simp [t, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_e,
      norm_sq_e] <;> norm_num <;>
    (rw [← real_inner_self_eq_norm_sq]
     simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
       inner_neg_right, inner_e]
     norm_num)

private theorem t_li : LinearIndependent ℝ ![t 1, t 2, t 3] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun x => ⟪x, e 0⟫) hg
  have h1 := congrArg (fun x => ⟪x, e 1⟫) hg
  have h2 := congrArg (fun x => ⟪x, e 2⟫) hg
  simp [Fin.sum_univ_three, t, inner_add_left, inner_sub_left, inner_smul_left, inner_e, norm_sq_e] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

private noncomputable def tb : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  basisOfLinearIndependentOfCardEqFinrank t_li (by simp)

private theorem t_superbase : IsSuperbase (span ℤ (Set.range tb)) t := by
  have h : superbaseOfBasis tb = t := by
    funext k
    fin_cases k <;> simp [superbaseOfBasis, tb, t] <;> abel
  exact h ▸ superbaseOfBasis_isSuperbase tb

private theorem t_neg : ∀ i j, i ≠ j → ⟪t i, t j⟫ < 0 := by
  intro i j hij
  rw [inner_t]
  simp [hij]

private theorem t_obtuse : IsObtuseSuperbase t := fun i j hij => (t_neg i j hij).le

/-- Non-vacuity of the uniqueness theorem. -/
example : ∃ σ : Equiv.Perm (Fin 4), t = t ∘ σ ∨ t = -(t ∘ σ) :=
  obtuse_superbase_unique_of_neg tb t_superbase t_obtuse t_neg t_superbase t_obtuse

/-- Non-vacuity of the coordinate-step theorem. -/
example : ∃ y : Fin 4 → ℤ, t 2 = sellingComb t y ∧ y 0 = 0 ∧
    ∀ m, sellingParam t m ≠ 0 → coordDiff y m ^ 2 ≤ 1 :=
  obtuse_superbase_coord_step tb t_superbase t_obtuse t_superbase t_obtuse 2

/-- Non-vacuity of the holohedry theorem, with the identity isometry. -/
example : ∃ σ : Equiv.Perm (Fin 4), ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    (∀ i, idIso (t i) = s • t (σ i)) ∧
    ∀ i j, i ≠ j → ⟪t (σ i), t (σ j)⟫ = ⟪t i, t j⟫ :=
  lattice_isometry_eq_signed_perm tb t_superbase t_obtuse t_neg idIso
    (fun _ hx => hx) (fun y hy => ⟨y, hy, rfl⟩)

end Coelestis.SolidState.SellingObtuseUniquenessTest
