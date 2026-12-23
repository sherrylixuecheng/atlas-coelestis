import Coelestis.SolidState.SellingReduction2D

/-!
# Tests for planar Selling reduction and the conorm form of the planar Bravais types

* Square lattice `ℤ²`: the reduced pair `(e₀, e₁)` gives the obtuse superbase
  `(e₀, -e₁, e₁ - e₀)` with conorms `(0, 1, 1)`, Gram data `(1, 0, 1)` and the square holohedry.
* A non-obtuse superbase `(-e₀, 2e₀ - e₁, e₁ - e₀)` of `ℤ²`, which one Selling step at the pair
  `(0, 2)` turns into the square superbase; known answer for the norm-sum identity
  `4 = 8 - 4 · 1`.
* Rectangular lattice `span_ℤ(e₀, 2e₁)`: conorms `(0, 1, 4)` and the primitive rectangular
  holohedry.
* Hexagonal lattice `span_ℤ(e₀, ½e₀ + (√3/2)e₁)`: conorms `(½, ½, ½)` and the hexagonal
  holohedry.
* The headline theorem applied to the standard basis.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.SellingReduction2DTest

open Coelestis.SolidState
open scoped RealInnerProductSpace
open Submodule

/-- Standard unit vectors of `ℝ²`. -/
private noncomputable def e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

private theorem inner_e (i j : Fin 2) : ⟪e i, e j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [e]
  · simp [e, EuclideanSpace.inner_single_left, h]

private theorem norm_e (i : Fin 2) : ‖e i‖ = 1 := by
  simp [e]

/-- The standard basis of `ℝ²`, spanning the square lattice `ℤ²`. -/
private noncomputable def stdBasis : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private theorem pair_eq_std : (![e 0, e 1] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ⇑stdBasis := by
  funext k
  fin_cases k <;> simp [stdBasis, e]

/-! ### Square lattice -/

/-- The obtuse superbase `(e₀, -e₁, e₁ - e₀)` of `ℤ²`. -/
private noncomputable def squareSb : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e 0, -e 1, e 1 - e 0]

private theorem square_data :
    IsPlanarSuperbase (span ℤ (Set.range stdBasis)) squareSb ∧
      IsObtusePlanarSuperbase squareSb ∧
      sellingConorm squareSb 0 1 = ⟪e 0, e 1⟫ ∧
      sellingConorm squareSb 0 2 = ⟪e 0, e 0⟫ - ⟪e 0, e 1⟫ ∧
      sellingConorm squareSb 1 2 = ⟪e 1, e 1⟫ - ⟪e 0, e 1⟫ :=
  obtuse_superbase_of_gauss_reduced (e 0) (e 1) (by rw [pair_eq_std])
    (by rw [inner_e]; norm_num) (by rw [inner_e, inner_e]; norm_num)
    (by rw [inner_e, inner_e]; norm_num)

/-- Non-vacuity: `squareSb` is an obtuse superbase of the square lattice. -/
private theorem sq_isSuperbase : IsPlanarSuperbase (span ℤ (Set.range stdBasis)) squareSb :=
  square_data.1

/-- Known answer: the conorms of the square superbase are `(0, 1, 1)`. -/
private theorem sq_conorms :
    sellingConorm squareSb 0 1 = 0 ∧ sellingConorm squareSb 0 2 = 1 ∧
      sellingConorm squareSb 1 2 = 1 := by
  obtain ⟨-, -, h01, h02, h12⟩ := square_data
  refine ⟨?_, ?_, ?_⟩
  · rw [h01, inner_e]
    norm_num
  · rw [h02, inner_e, inner_e]
    norm_num
  · rw [h12, inner_e, inner_e]
    norm_num

/-- Known answer: the Gram data of `(squareSb₀, -squareSb₁) = (e₀, e₁)` are `(1, 0, 1)`,
computed directly. -/
private theorem sq_gram : ⟪squareSb 0, squareSb 0⟫ = 1 ∧ ⟪squareSb 0, -squareSb 1⟫ = 0 ∧
    ⟪-squareSb 1, -squareSb 1⟫ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [squareSb, inner_e, norm_e]

/-- Pattern `0 = p < q = r`: the square holohedry, of order eight. -/
example : holohedry ⟪squareSb 0, squareSb 0⟫ ⟪squareSb 0, -squareSb 1⟫ ⟪-squareSb 1, -squareSb 1⟫ =
    ↑squareHolohedry := by
  obtain ⟨g0, g1, g2⟩ := sq_gram
  rw [g0, g1, g2]
  have h := holohedry_sellingConorm_square (p := 0) (q := 1) (r := 1) rfl one_pos rfl
  simpa using h

/-! ### One Selling step -/

/-- A non-obtuse superbase of `ℤ²`. -/
private noncomputable def skew : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![-e 0, e 0 + e 0 - e 1, e 1 - e 0]

private theorem skew_eq_sellingMove : skew = planarSellingMove squareSb 0 2 := by
  funext k
  fin_cases k <;> simp [skew, squareSb, planarSellingMove]; abel

private theorem skew_isSuperbase : IsPlanarSuperbase (span ℤ (Set.range stdBasis)) skew :=
  skew_eq_sellingMove ▸ sq_isSuperbase.sellingMove (by decide)

private theorem inner_skew_02 : ⟪skew 0, skew 2⟫ = 1 := by
  norm_num [skew, inner_sub_right, inner_neg_left, inner_e, norm_e]

/-- The skew superbase is not obtuse. -/
private theorem skew_not_obtuse : ¬ IsObtusePlanarSuperbase skew := by
  intro h
  have := h 0 2 (by decide)
  rw [inner_skew_02] at this
  norm_num at this

/-- One Selling step turns the skew superbase into the obtuse square superbase. -/
private theorem skew_sellingStep : PlanarSellingStep skew squareSb := by
  refine ⟨0, 2, by decide, by rw [inner_skew_02]; norm_num, ?_⟩
  funext k
  fin_cases k <;> simp [skew, squareSb, planarSellingMove]; abel

private theorem normSum_sq : planarSuperbaseNormSum squareSb = 4 := by
  norm_num [planarSuperbaseNormSum, Fin.sum_univ_three, squareSb, norm_sub_sq_real, inner_e,
    norm_e]

private theorem normSum_skew : planarSuperbaseNormSum skew = 8 := by
  norm_num [planarSuperbaseNormSum, Fin.sum_univ_three, skew, norm_sub_sq_real,
    norm_add_sq_real, inner_add_left, inner_e, norm_e]

/-- Known answer for the norm-sum identity: `4 = 8 - 4 · ⟪skew₀, skew₂⟫ = 8 - 4`. -/
example : planarSuperbaseNormSum (planarSellingMove skew 0 2) = 4 := by
  rw [planarSuperbaseNormSum_sellingMove skew skew_isSuperbase.1 (by decide), normSum_skew,
    inner_skew_02]
  norm_num

/-! ### Rectangular lattice -/

/-- Second basis vector `2e₁` of the rectangular lattice `span_ℤ(e₀, 2e₁)`. -/
private noncomputable def y2 : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e 1

private theorem inner_e0_y2 : ⟪e 0, y2⟫ = 0 := by
  norm_num [y2, real_inner_smul_right, inner_e]

private theorem inner_y2_y2 : ⟪y2, y2⟫ = 4 := by
  unfold y2
  rw [real_inner_smul_left, real_inner_smul_right, inner_e]
  norm_num

private theorem rect_data :
    IsPlanarSuperbase (span ℤ (Set.range ![e 0, y2])) ![e 0, -y2, y2 - e 0] ∧
      IsObtusePlanarSuperbase ![e 0, -y2, y2 - e 0] ∧
      sellingConorm ![e 0, -y2, y2 - e 0] 0 1 = ⟪e 0, y2⟫ ∧
      sellingConorm ![e 0, -y2, y2 - e 0] 0 2 = ⟪e 0, e 0⟫ - ⟪e 0, y2⟫ ∧
      sellingConorm ![e 0, -y2, y2 - e 0] 1 2 = ⟪y2, y2⟫ - ⟪e 0, y2⟫ :=
  obtuse_superbase_of_gauss_reduced (e 0) y2 rfl (le_of_eq inner_e0_y2.symm)
    (by rw [inner_e0_y2, inner_e]; norm_num) (by rw [inner_y2_y2, inner_e]; norm_num)

/-- Known answer: conorms `(0, 1, 4)` of the rectangular superbase. -/
private theorem rect_conorms :
    sellingConorm ![e 0, -y2, y2 - e 0] 0 1 = 0 ∧
      sellingConorm ![e 0, -y2, y2 - e 0] 0 2 = 1 ∧
      sellingConorm ![e 0, -y2, y2 - e 0] 1 2 = 4 := by
  obtain ⟨-, -, h01, h02, h12⟩ := rect_data
  refine ⟨?_, ?_, ?_⟩
  · rw [h01, inner_e0_y2]
  · rw [h02, inner_e0_y2, inner_e]
    norm_num
  · rw [h12, inner_e0_y2, inner_y2_y2]
    norm_num

/-- Pattern `0 = p < q < r` with `(p, q, r) = (0, 1, 4)`: the primitive rectangular holohedry. -/
example : holohedry 1 0 4 = ↑rectangularHolohedry := by
  have h := holohedry_sellingConorm_rectangular (p := 0) (q := 1) (r := 4) rfl one_pos
    (by norm_num)
  simpa using h

/-! ### Hexagonal lattice -/

/-- Second basis vector `½e₀ + (√3/2)e₁` of the hexagonal lattice. -/
private noncomputable def yh : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • e 0 + (Real.sqrt 3 / 2) • e 1

private theorem inner_e0_yh : ⟪e 0, yh⟫ = 1 / 2 := by
  norm_num [yh, inner_add_right, real_inner_smul_right, inner_e, norm_e]

private theorem inner_yh_yh : ⟪yh, yh⟫ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp only [yh, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_e]
  norm_num
  nlinarith [h3, Real.sqrt_nonneg 3]

private theorem hex_data :
    IsPlanarSuperbase (span ℤ (Set.range ![e 0, yh])) ![e 0, -yh, yh - e 0] ∧
      IsObtusePlanarSuperbase ![e 0, -yh, yh - e 0] ∧
      sellingConorm ![e 0, -yh, yh - e 0] 0 1 = ⟪e 0, yh⟫ ∧
      sellingConorm ![e 0, -yh, yh - e 0] 0 2 = ⟪e 0, e 0⟫ - ⟪e 0, yh⟫ ∧
      sellingConorm ![e 0, -yh, yh - e 0] 1 2 = ⟪yh, yh⟫ - ⟪e 0, yh⟫ :=
  obtuse_superbase_of_gauss_reduced (e 0) yh rfl (by rw [inner_e0_yh]; norm_num)
    (by rw [inner_e0_yh, inner_e]; norm_num) (by rw [inner_yh_yh, inner_e]; norm_num)

/-- Known answer: all three conorms of the hexagonal superbase equal `½`. -/
private theorem hex_conorms :
    sellingConorm ![e 0, -yh, yh - e 0] 0 1 = 1 / 2 ∧
      sellingConorm ![e 0, -yh, yh - e 0] 0 2 = 1 / 2 ∧
      sellingConorm ![e 0, -yh, yh - e 0] 1 2 = 1 / 2 := by
  obtain ⟨-, -, h01, h02, h12⟩ := hex_data
  refine ⟨?_, ?_, ?_⟩
  · rw [h01, inner_e0_yh]
  · rw [h02, inner_e0_yh, inner_e]
    norm_num
  · rw [h12, inner_e0_yh, inner_yh_yh]
    norm_num

/-- Pattern `0 < p = q = r` with all conorms `½`: the hexagonal holohedry, Gram data
`(1, ½, 1)`. -/
example : holohedry 1 (1 / 2) 1 = ↑hexagonalHolohedry := by
  have h := holohedry_sellingConorm_hexagonal (p := 1 / 2) (q := 1 / 2) (r := 1 / 2)
    (by norm_num) rfl rfl
  rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num] at h
  exact h

/-! ### Headline theorems on the standard basis -/

example : ∃ w, Relation.ReflTransGen PlanarSellingStep (planarSuperbaseOfBasis stdBasis) w ∧
    IsPlanarSuperbase (span ℤ (Set.range stdBasis)) w ∧ IsObtusePlanarSuperbase w :=
  planar_selling_reduction stdBasis

example : ∃ w, IsPlanarSuperbase (span ℤ (Set.range stdBasis)) w ∧ IsObtusePlanarSuperbase w ∧
    sellingConorm w 0 1 ≤ sellingConorm w 0 2 ∧ sellingConorm w 0 2 ≤ sellingConorm w 1 2 ∧
    span ℤ (Set.range ![w 0, -w 1]) = span ℤ (Set.range stdBasis) ∧
    LinearIndependent ℝ ![w 0, -w 1] ∧
    ⟪w 0, w 0⟫ = sellingConorm w 0 1 + sellingConorm w 0 2 ∧
    ⟪w 0, -w 1⟫ = sellingConorm w 0 1 ∧
    ⟪-w 1, -w 1⟫ = sellingConorm w 0 1 + sellingConorm w 1 2 ∧
    IsPlanarBravaisHolohedry (holohedry ⟪w 0, w 0⟫ ⟪w 0, -w 1⟫ ⟪-w 1, -w 1⟫) :=
  planar_selling_bravais stdBasis

end Coelestis.SolidState.SellingReduction2DTest
