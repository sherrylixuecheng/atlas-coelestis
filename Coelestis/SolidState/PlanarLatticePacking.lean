import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic
import LeanCondensedMatter.Crystal.LatticePointGroup.PlanarReduction
import Coelestis.SolidState.ReducedBasisMinima

/-!
# SS-45 · Optimal planar lattice packing: the lattice case of Thue's theorem

Setting (the one of the imported Gauss reduction, SS-08): `V` is a finite-dimensional real
inner-product space and `L : Submodule ℤ V` is a discrete rank-two lattice, i.e. it carries the
discrete topology and has an integral basis `b : Module.Basis (Fin 2) ℤ L`. `V` itself need not be
two-dimensional; for `V = EuclideanSpace ℝ (Fin 2)` the lattice is a full lattice of the plane.

The cell area is defined through the Gram determinant of an integral basis,
`cellArea b = √(⟪b₀, b₀⟫ ⟪b₁, b₁⟫ - ⟪b₀, b₁⟫²)`, the area of the fundamental parallelogram
spanned by `b₀, b₁` in the plane of the lattice. It is proved to be independent of the integral
basis (`latticeGramDet_basis_indep`, `cellArea_basis_indep`): a change of integral basis has an
integer matrix of determinant `±1`, which multiplies the Gram determinant by `1`.

Packing hypothesis: disks of radius `ρ ≥ 0` centred at the lattice points have disjoint interiors
exactly when `2ρ ≤ ‖x‖` for every nonzero `x ∈ L` (`hPack`). Their packing density in the plane of
the lattice is `π ρ² / cellArea b`.

Proved:
* `two_sqrt_three_mul_sq_le_cellArea`: `2√3 ρ² ≤ cellArea b`; with `d = 2ρ` this is
  `cellArea ≥ (√3/2) d²` for any lower bound `d` of the nonzero lattice norms;
* `lattice_packing_density_le`: `π ρ² / cellArea b ≤ π / √12`;
* `hexagonal_cellArea`, `hexagonal_packing_density_eq`: a basis with `‖b₀‖ = ‖b₁‖` and
  `2 |⟪b₀, b₁⟫| = ‖b₀‖²` (hexagonal Gram matrix) has `cellArea = (√3/2) ‖b₀‖²`, disks of radius
  `‖b₀‖/2` satisfy the packing hypothesis, and their density equals `π / √12`;
* `reduced_basis_hexagonal_of_cellArea_eq`: if `ρ > 0` and `cellArea b = 2√3 ρ²` (density exactly
  `π / √12`) then `L` has an integral basis with `‖c₀‖ = ‖c₁‖ = 2ρ` and `2 |⟪c₀, c₁⟫| = ‖c₀‖²`,
  i.e. the lattice is hexagonal with minimal distance `2ρ`.

Proof sketch: by SS-08 (`exists_gauss_reduced_basis`) choose an integral basis `c` with
`‖c₀‖ ≤ ‖c₁‖` and `2 |⟪c₀, c₁⟫| ≤ ‖c₀‖²`. Then
`G₀₀ G₁₁ - G₀₁² ≥ G₀₀² - G₀₀²/4 = (3/4) ‖c₀‖⁴ ≥ (3/4) (2ρ)⁴`, and the Gram determinant does not
depend on the basis. Attainment uses the vector form of the successive-minima bound (SS-16 in
Gram coordinates; `reduced_basis_first_minimum`) to show that `‖b₀‖` is the minimal nonzero norm.

Not covered: Thue's theorem for arbitrary (non-lattice) disk packings, packings of other convex
bodies, the identification of `cellArea` with Mathlib's `ZLattice.covolume` (for full lattices of
`EuclideanSpace ℝ (Fin 2)`), and the uniqueness of the optimal lattice up to similarity beyond the
Gram-matrix characterization above.
Catalogue id: SS-?? (proposed extension of SS-08; not registered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gram determinant `⟪b₀, b₀⟫ ⟪b₁, b₁⟫ - ⟪b₀, b₁⟫²` of an integral basis of a rank-two lattice:
the squared area of its fundamental parallelogram. -/
noncomputable def latticeGramDet {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L) : ℝ :=
  ⟪((b 0 : L) : V), ((b 0 : L) : V)⟫ * ⟪((b 1 : L) : V), ((b 1 : L) : V)⟫ -
    ⟪((b 0 : L) : V), ((b 1 : L) : V)⟫ ^ 2

/-- Area of the fundamental parallelogram of an integral basis of a rank-two lattice. -/
noncomputable def cellArea {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L) : ℝ :=
  Real.sqrt (latticeGramDet b)

/-- The Gram determinant is the determinant of Mathlib's Gram matrix of the basis. -/
theorem latticeGramDet_eq_det_gram {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L) :
    latticeGramDet b = (Matrix.gram ℝ fun i => ((b i : L) : V)).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.gram_apply, real_inner_comm ((b 0 : L) : V) ((b 1 : L) : V)]
  unfold latticeGramDet
  ring

/-- A lattice vector in the coordinates of an integral basis, as a real combination in `V`. -/
private lemma coe_eq_repr_combination {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L)
    (x : L) :
    (x : V) = ((b.repr x 0 : ℤ) : ℝ) • ((b 0 : L) : V) +
      ((b.repr x 1 : ℤ) : ℝ) • ((b 1 : L) : V) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Int.cast_smul_eq_zsmul]

/-- Basis independence: two integral bases of the same rank-two lattice have the same Gram
determinant. -/
theorem latticeGramDet_basis_indep {L : Submodule ℤ V} (b c : Module.Basis (Fin 2) ℤ L) :
    latticeGramDet c = latticeGramDet b := by
  have hMul : (b.toMatrix c).det * (c.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have hUnit : (b.toMatrix c).det ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hMul with h | h <;> rw [h] <;> norm_num
  rw [Matrix.det_fin_two] at hUnit
  simp only [Module.Basis.toMatrix_apply] at hUnit
  have hDet : (((b.repr (c 0) 0 : ℤ) : ℝ) * ((b.repr (c 1) 1 : ℤ) : ℝ) -
      ((b.repr (c 1) 0 : ℤ) : ℝ) * ((b.repr (c 0) 1 : ℤ) : ℝ)) ^ 2 = 1 := by
    exact_mod_cast hUnit
  unfold latticeGramDet
  rw [coe_eq_repr_combination b (c 0), coe_eq_repr_combination b (c 1)]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm ((b 0 : L) : V) ((b 1 : L) : V)]
  linear_combination
    (⟪((b 0 : L) : V), ((b 0 : L) : V)⟫ * ⟪((b 1 : L) : V), ((b 1 : L) : V)⟫ -
      ⟪((b 0 : L) : V), ((b 1 : L) : V)⟫ ^ 2) * hDet

/-- Basis independence of the cell area. -/
theorem cellArea_basis_indep {L : Submodule ℤ V} (b c : Module.Basis (Fin 2) ℤ L) :
    cellArea c = cellArea b := by
  unfold cellArea
  rw [latticeGramDet_basis_indep b c]

/-- For a Lagrange-Gauss reduced integral basis, `‖b₀‖` is a lower bound of the norms of all
nonzero lattice vectors (lattice form of SS-16). -/
theorem reduced_basis_norm_le {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L)
    (hOrder : ‖((b 0 : L) : V)‖ ≤ ‖((b 1 : L) : V)‖)
    (hRed : 2 * |⟪((b 0 : L) : V), ((b 1 : L) : V)⟫| ≤ ‖((b 0 : L) : V)‖ ^ 2)
    (x : L) (hx : x ≠ 0) :
    ‖((b 0 : L) : V)‖ ≤ ‖(x : V)‖ := by
  have hPair : b.repr x 0 ≠ 0 ∨ b.repr x 1 ≠ 0 := by
    by_contra! hBoth
    apply hx
    have hCoe := coe_eq_repr_combination b x
    simp only [hBoth.1, hBoth.2, Int.cast_zero, zero_smul, add_zero] at hCoe
    exact Submodule.coe_eq_zero.mp hCoe
  rw [coe_eq_repr_combination b x]
  exact reduced_basis_first_minimum _ _ hOrder hRed _ _ hPair

/-- SS-08 in norm form: a discrete rank-two lattice has a reduced integral basis. -/
private lemma exists_reduced_basis [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (b : Module.Basis (Fin 2) ℤ L) :
    ∃ c : Module.Basis (Fin 2) ℤ L, ‖((c 0 : L) : V)‖ ≤ ‖((c 1 : L) : V)‖ ∧
      2 * |⟪((c 0 : L) : V), ((c 1 : L) : V)⟫| ≤ ‖((c 0 : L) : V)‖ ^ 2 := by
  obtain ⟨c, hc⟩ := LeanCondensedMatter.Crystal.latticePointGroup.exists_gauss_reduced_basis L b
  simp only [Matrix.gram_apply] at hc
  rw [real_inner_self_eq_norm_sq ((c 0 : L) : V), real_inner_self_eq_norm_sq ((c 1 : L) : V)]
    at hc
  exact ⟨c, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc.1, hc.2⟩

/-- For a reduced basis, `G₀₀ G₁₁ - G₀₁² ≥ (3/4) G₀₀²`. -/
private lemma reduced_gramDet_lower {L : Submodule ℤ V} (c : Module.Basis (Fin 2) ℤ L)
    (hOrder : ‖((c 0 : L) : V)‖ ≤ ‖((c 1 : L) : V)‖)
    (hRed : 2 * |⟪((c 0 : L) : V), ((c 1 : L) : V)⟫| ≤ ‖((c 0 : L) : V)‖ ^ 2) :
    3 / 4 * (‖((c 0 : L) : V)‖ ^ 2) ^ 2 ≤ latticeGramDet c := by
  unfold latticeGramDet
  rw [real_inner_self_eq_norm_sq ((c 0 : L) : V), real_inner_self_eq_norm_sq ((c 1 : L) : V)]
  have h0 : 0 ≤ ‖((c 0 : L) : V)‖ ^ 2 := sq_nonneg _
  have h1 : ‖((c 0 : L) : V)‖ ^ 2 * ‖((c 0 : L) : V)‖ ^ 2 ≤
      ‖((c 0 : L) : V)‖ ^ 2 * ‖((c 1 : L) : V)‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOrder 2) h0
  have h2 : (2 * |⟪((c 0 : L) : V), ((c 1 : L) : V)⟫|) ^ 2 ≤ (‖((c 0 : L) : V)‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hRed 2
  rw [mul_pow, sq_abs] at h2
  nlinarith [h1, h2]

private lemma sqrt_twelve : Real.sqrt 12 = 2 * Real.sqrt 3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity) 3,
    Real.sqrt_sq (by norm_num)]

/-- Lattice packing bound: if disks of radius `ρ ≥ 0` around the points of a discrete rank-two
lattice do not overlap, the cell area is at least `2√3 ρ²`. -/
theorem two_sqrt_three_mul_sq_le_cellArea [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (b : Module.Basis (Fin 2) ℤ L) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hPack : ∀ x : L, x ≠ 0 → 2 * ρ ≤ ‖(x : V)‖) :
    2 * Real.sqrt 3 * ρ ^ 2 ≤ cellArea b := by
  obtain ⟨c, hOrder, hRed⟩ := exists_reduced_basis L b
  have hLow := reduced_gramDet_lower c hOrder hRed
  have hP : 2 * ρ ≤ ‖((c 0 : L) : V)‖ := hPack (c 0) (c.ne_zero 0)
  have hSq : (2 * ρ) ^ 2 ≤ ‖((c 0 : L) : V)‖ ^ 2 := pow_le_pow_left₀ (by linarith) hP 2
  have hSq2 : ((2 * ρ) ^ 2) ^ 2 ≤ (‖((c 0 : L) : V)‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hSq 2
  have hDet : 12 * ρ ^ 4 ≤ latticeGramDet b := by
    rw [← latticeGramDet_basis_indep b c]
    nlinarith [hLow, hSq2]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hTarget : (2 * Real.sqrt 3 * ρ ^ 2) ^ 2 = 12 * ρ ^ 4 := by
    linear_combination (4 * ρ ^ 4) * h3
  unfold cellArea
  calc 2 * Real.sqrt 3 * ρ ^ 2 = Real.sqrt ((2 * Real.sqrt 3 * ρ ^ 2) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (latticeGramDet b) := Real.sqrt_le_sqrt (by rw [hTarget]; exact hDet)

/-- Packing density of non-overlapping equal disks centred on a discrete rank-two lattice is at
most `π / √12`. -/
theorem lattice_packing_density_le [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (b : Module.Basis (Fin 2) ℤ L) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hPack : ∀ x : L, x ≠ 0 → 2 * ρ ≤ ‖(x : V)‖) :
    Real.pi * ρ ^ 2 / cellArea b ≤ Real.pi / Real.sqrt 12 := by
  have hMain := two_sqrt_three_mul_sq_le_cellArea L b ρ hρ hPack
  rcases hρ.eq_or_lt with hZero | hPos
  · have hVal : Real.pi * ρ ^ 2 / cellArea b = 0 := by
      rw [← hZero]
      simp
    rw [hVal]
    positivity
  · have hA : 0 < cellArea b := lt_of_lt_of_le (mul_pos (by positivity) (pow_pos hPos 2)) hMain
    rw [sqrt_twelve, div_le_div_iff₀ hA (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hMain Real.pi_pos.le]

/-- A basis with hexagonal Gram matrix has Gram determinant `(3/4) ‖b₀‖⁴`. -/
private lemma hexagonal_latticeGramDet {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L)
    (hEq : ‖((b 0 : L) : V)‖ = ‖((b 1 : L) : V)‖)
    (hHex : 2 * |⟪((b 0 : L) : V), ((b 1 : L) : V)⟫| = ‖((b 0 : L) : V)‖ ^ 2) :
    latticeGramDet b = 3 / 4 * ‖((b 0 : L) : V)‖ ^ 4 := by
  have hSq : 4 * ⟪((b 0 : L) : V), ((b 1 : L) : V)⟫ ^ 2 = (‖((b 0 : L) : V)‖ ^ 2) ^ 2 := by
    rw [← hHex, mul_pow, sq_abs]
    norm_num
  unfold latticeGramDet
  rw [real_inner_self_eq_norm_sq ((b 0 : L) : V), real_inner_self_eq_norm_sq ((b 1 : L) : V),
    ← hEq]
  linear_combination (-1 / 4 : ℝ) * hSq

/-- Known answer: a hexagonal basis has cell area `(√3/2) ‖b₀‖²`. -/
theorem hexagonal_cellArea {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L)
    (hEq : ‖((b 0 : L) : V)‖ = ‖((b 1 : L) : V)‖)
    (hHex : 2 * |⟪((b 0 : L) : V), ((b 1 : L) : V)⟫| = ‖((b 0 : L) : V)‖ ^ 2) :
    cellArea b = Real.sqrt 3 / 2 * ‖((b 0 : L) : V)‖ ^ 2 := by
  unfold cellArea
  rw [hexagonal_latticeGramDet b hEq hHex]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [show (3 / 4 : ℝ) * ‖((b 0 : L) : V)‖ ^ 4 =
      (Real.sqrt 3 / 2 * ‖((b 0 : L) : V)‖ ^ 2) ^ 2 by
    linear_combination (-(‖((b 0 : L) : V)‖ ^ 4 / 4)) * h3]
  exact Real.sqrt_sq (by positivity)

/-- Equality case: the hexagonal lattice packs disks of radius `‖b₀‖/2` without overlap and
with density exactly `π / √12`. -/
theorem hexagonal_packing_density_eq {L : Submodule ℤ V} (b : Module.Basis (Fin 2) ℤ L)
    (hEq : ‖((b 0 : L) : V)‖ = ‖((b 1 : L) : V)‖)
    (hHex : 2 * |⟪((b 0 : L) : V), ((b 1 : L) : V)⟫| = ‖((b 0 : L) : V)‖ ^ 2) :
    (∀ x : L, x ≠ 0 → 2 * (‖((b 0 : L) : V)‖ / 2) ≤ ‖(x : V)‖) ∧
      Real.pi * (‖((b 0 : L) : V)‖ / 2) ^ 2 / cellArea b = Real.pi / Real.sqrt 12 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [show 2 * (‖((b 0 : L) : V)‖ / 2) = ‖((b 0 : L) : V)‖ by ring]
    exact reduced_basis_norm_le b hEq.le hHex.le x hx
  · have hb0 : ((b 0 : L) : V) ≠ 0 := fun h => b.ne_zero 0 (Submodule.coe_eq_zero.mp h)
    have ha : 0 < ‖((b 0 : L) : V)‖ := norm_pos_iff.mpr hb0
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hDen : Real.sqrt 3 / 2 * ‖((b 0 : L) : V)‖ ^ 2 ≠ 0 :=
      (mul_pos (by positivity) (pow_pos ha 2)).ne'
    have hTwo : 2 * Real.sqrt 3 ≠ 0 := (mul_pos two_pos h3).ne'
    rw [hexagonal_cellArea b hEq hHex, sqrt_twelve, div_eq_div_iff hDen hTwo]
    ring

/-- Rigidity of the equality case: if the cell area equals `2√3 ρ²` for a packing radius
`ρ > 0`, the lattice has an integral basis with hexagonal Gram matrix and minimal distance `2ρ`. -/
theorem reduced_basis_hexagonal_of_cellArea_eq [FiniteDimensional ℝ V] (L : Submodule ℤ V)
    [DiscreteTopology L] (b : Module.Basis (Fin 2) ℤ L) (ρ : ℝ) (hρ : 0 < ρ)
    (hPack : ∀ x : L, x ≠ 0 → 2 * ρ ≤ ‖(x : V)‖)
    (hArea : cellArea b = 2 * Real.sqrt 3 * ρ ^ 2) :
    ∃ c : Module.Basis (Fin 2) ℤ L, ‖((c 0 : L) : V)‖ = 2 * ρ ∧ ‖((c 1 : L) : V)‖ = 2 * ρ ∧
      2 * |⟪((c 0 : L) : V), ((c 1 : L) : V)⟫| = ‖((c 0 : L) : V)‖ ^ 2 := by
  obtain ⟨c, hOrder, hRed⟩ := exists_reduced_basis L b
  refine ⟨c, ?_⟩
  have hLow := reduced_gramDet_lower c hOrder hRed
  have hIndep := latticeGramDet_basis_indep b c
  have hNonneg : 0 ≤ latticeGramDet b := by
    rw [← hIndep]
    exact le_trans (by positivity) hLow
  have hSqA : cellArea b ^ 2 = latticeGramDet b := Real.sq_sqrt hNonneg
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hDetVal : latticeGramDet c = 12 * ρ ^ 4 := by
    rw [hIndep, ← hSqA, hArea]
    linear_combination (4 * ρ ^ 4) * h3
  have hP : 2 * ρ ≤ ‖((c 0 : L) : V)‖ := hPack (c 0) (c.ne_zero 0)
  have hSq : (2 * ρ) ^ 2 ≤ ‖((c 0 : L) : V)‖ ^ 2 := pow_le_pow_left₀ (by linarith) hP 2
  have hSq2 : ((2 * ρ) ^ 2) ^ 2 ≤ (‖((c 0 : L) : V)‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hSq 2
  -- the first squared length is pinned to `4ρ²`
  have hA4 : (‖((c 0 : L) : V)‖ ^ 2) ^ 2 = (4 * ρ ^ 2) ^ 2 :=
    le_antisymm (by nlinarith [hLow, hDetVal]) (by nlinarith [hSq2])
  have ha2 : ‖((c 0 : L) : V)‖ ^ 2 = 4 * ρ ^ 2 :=
    (sq_eq_sq₀ (sq_nonneg _) (by positivity)).1 hA4
  have ha : ‖((c 0 : L) : V)‖ = 2 * ρ :=
    (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 (by rw [ha2]; ring)
  -- the Gram determinant in norm coordinates
  have hDet' : ‖((c 0 : L) : V)‖ ^ 2 * ‖((c 1 : L) : V)‖ ^ 2 -
      ⟪((c 0 : L) : V), ((c 1 : L) : V)⟫ ^ 2 = 12 * ρ ^ 4 := by
    rw [← real_inner_self_eq_norm_sq ((c 0 : L) : V),
      ← real_inner_self_eq_norm_sq ((c 1 : L) : V)]
    exact hDetVal
  have h2 : (2 * |⟪((c 0 : L) : V), ((c 1 : L) : V)⟫|) ^ 2 ≤ (‖((c 0 : L) : V)‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hRed 2
  rw [mul_pow, sq_abs] at h2
  rw [ha2] at hDet' h2
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hb1le : ‖((c 1 : L) : V)‖ ^ 2 ≤ 4 * ρ ^ 2 := by
    by_contra! hGt
    have hProd := mul_pos hρ2 (sub_pos.mpr hGt)
    nlinarith [hDet', h2, hProd]
  have hb1ge : 4 * ρ ^ 2 ≤ ‖((c 1 : L) : V)‖ ^ 2 := by
    rw [← ha2]
    exact pow_le_pow_left₀ (norm_nonneg _) hOrder 2
  have hb1sq : ‖((c 1 : L) : V)‖ ^ 2 = 4 * ρ ^ 2 := le_antisymm hb1le hb1ge
  have hb1 : ‖((c 1 : L) : V)‖ = 2 * ρ :=
    (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 (by rw [hb1sq]; ring)
  rw [hb1sq] at hDet'
  refine ⟨ha, hb1, ?_⟩
  refine (sq_eq_sq₀ (by positivity) (sq_nonneg _)).1 ?_
  rw [mul_pow, sq_abs, ha2]
  linear_combination (-4 : ℝ) * hDet'

end Coelestis.SolidState
