import Coelestis.SolidState.ConventionalGridCoordinateConversionAssembly

/-!
# Exact cubic examples in conventional arithmetic frames (SS-11)

A basis with unit Gram is an orthonormal coordinate frame. Aligning its
coordinate matrix with the physical Cartesian basis yields the orthogonal
frame required by the cubic conventional-cell contract. For the exact
primitive example the half-period unit rescales the doubled P grid. For
the exact centred examples the supplied doubled I or F grid already uses
the chosen coordinate unit. Each example therefore satisfies its specified
cubic conventional type and has the full order-forty-eight holohedry.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private lemma indexed_point_injective : Function.Injective cubicIndexedPoint := by
  intro p q h
  exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))

private lemma cartesian_basis_axes :
    (cartesian).equivFun = WithLp.linearEquiv 2 ℝ V3 := by
  rw [OrthonormalBasis.coe_toBasis_repr]
  apply LinearEquiv.ext
  intro x
  funext i
  rfl

/-- A unit-Gram frame and the exact doubled lattice grid give a cubic conventional
cell with the specified positive cell side length and centring. -/
theorem cubic_centering_of_unit_gram_grid (L : Submodule ℤ E3) (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (d : Basis3) (hd : RealBasisHasGram d 1) (a : ℝ) (ha : 0 < a)
    (hGrid : (fun x : V3 => d.equivFun.symm ((a / 2 : ℝ) • x)) ''
      (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3)) :
    CubicConventionalCentering L S := by
  let F := d.equivFun.symm
  let e := F.trans (cartesian).equivFun
  let Q := e.toLinearMap.toMatrix'
  have hQ (x : V3) : Q *ᵥ x = (cartesian).equivFun (F x) :=
    LinearMap.toMatrix'_mulVec e.toLinearMap x
  have hInner (x y : E3) : ⟪x, y⟫ = (cartesian).equivFun y ⬝ᵥ (cartesian).equivFun x := by
    rw [cartesian_basis_axes]
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]
  have hQGram (x y : V3) : y ⬝ᵥ ((Qᵀ * Q) *ᵥ x) = y ⬝ᵥ x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, hQ, hQ,
      ← hInner (F y) (F x), hd y x, Matrix.one_mulVec, dotProduct_comm]
  have hQtQ : Qᵀ * Q = 1 := by
    apply Matrix.mulVec_injective
    funext x
    funext i
    simpa only [single_dotProduct, one_mul, Matrix.one_mulVec] using hQGram x (Pi.single i 1)
  have hOrt : Qᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr (by simpa only [Matrix.transpose_transpose] using hQtQ)
  refine ⟨hS, Qᵀ, a, hOrt, ha, fun x y z => ?_⟩
  have hPoint : cubicFramePoint Qᵀ ((a / 2) * x) ((a / 2) * y) ((a / 2) * z) =
      F ((a / 2) • cubicIndexedPoint (x,y,z)) := by
    have he : ![(a / 2) * x, (a / 2) * y, (a / 2) * z] = (a / 2 : ℝ) • cubicIndexedPoint (x,y,z) := by
      funext i
      fin_cases i <;> rfl
    change (cartesian).equivFun.symm ((Qᵀ)ᵀ *ᵥ _) = _
    rw [Matrix.transpose_transpose, he, hQ, LinearEquiv.symm_apply_apply]
  rw [hPoint]
  change F ((a / 2) • cubicIndexedPoint (x,y,z)) ∈ (L : Set E3) ↔ (x,y,z) ∈ cubicDoubledGrid S
  rw [← hGrid]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
    have hs : (a / 2 : ℝ) ≠ 0 := by positivity
    have hEq := smul_right_injective V3 hs (F.injective he)
    exact indexed_point_injective hEq ▸ hp
  · intro hp
    exact ⟨cubicIndexedPoint (x,y,z), ⟨(x,y,z), hp, rfl⟩, rfl⟩

private lemma unit_frame_integer_image (b : Basis3)
    (hGrid : LatticeHasCoordinateGrid b b conventionalIntegerGrid) :
    b.equivFun.symm '' conventionalIntegerGrid = (Submodule.span ℤ (Set.range b) : Set E3) := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (hGrid v).mpr hv
  · intro hx
    obtain ⟨v, rfl⟩ := b.equivFun.symm.surjective x
    exact ⟨v, (hGrid v).mp hx, rfl⟩

private lemma cubic_centered_label_realized (fcc : Bool) :
    ∃ b : Basis3, Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48 ∧
      CubicConventionalCentering (Submodule.span ℤ (Set.range b)) (if fcc then orthoF else orthoI) := by
  obtain ⟨d, b, hGram, hOrder, hPoints⟩ := centered_cubic_actual_example fcc
  let L := Submodule.span ℤ (Set.range b)
  let S := if fcc then orthoF else orthoI
  have hS : S = orthoP ∨ S = orthoI ∨ S = orthoF := by
    cases fcc
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  refine ⟨b, hOrder, cubic_centering_of_unit_gram_grid L S hS d hGram 2 (by norm_num) ?_⟩
  simp only [div_self (show (2 : ℝ) ≠ 0 by norm_num), one_smul]
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact (hPoints p).mpr hp
  · intro hx
    obtain ⟨v, rfl⟩ := d.equivFun.symm.surjective x
    let p := (v 0, v 1, v 2)
    have he : cubicIndexedPoint p = v := by funext i; fin_cases i <;> rfl
    rw [← he] at hx ⊢
    exact ⟨cubicIndexedPoint p, ⟨p, (hPoints p).mp hx, rfl⟩, rfl⟩

/-- All three specified cubic conventional centring types occur in actual order-48 lattices. -/
theorem cubic_conventional_labels_realized (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF) :
    ∃ b : Basis3, Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48 ∧
      CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S := by
  rcases hS with rfl | rfl | rfl
  · obtain ⟨b, ⟨hGram, hGrid⟩, hOrder⟩ := every_bravais_conventional_type_realized .cP
    let L := Submodule.span ℤ (Set.range b)
    refine ⟨b, hOrder, cubic_centering_of_unit_gram_grid L orthoP (Or.inl rfl) b hGram 1
      (by norm_num) ?_⟩
    have hOffset : orthoIndexedResidue '' orthoP = ({0} : Set (Fin 3 → Fin 2)) := by
      have h0 : orthoIndexedResidue (0 : OrthoParity) = 0 := by funext i; fin_cases i <;> rfl
      simp [orthoP, h0]
    rw [cubic_doubled_grid_as_half_grid, hOffset, primitive_conventional_half_grid_eq, Set.image_image]
    have hF (x : V3) : b.equivFun.symm ((1 / 2 : ℝ) • ((2 : ℝ) • x)) = b.equivFun.symm x := by
      rw [smul_smul]
      norm_num
    simp only [hF]
    exact unit_frame_integer_image b hGrid
  · exact cubic_centered_label_realized false
  · exact cubic_centered_label_realized true

end Coelestis.SolidState
