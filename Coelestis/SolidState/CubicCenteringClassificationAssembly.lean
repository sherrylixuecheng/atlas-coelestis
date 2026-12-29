import Coelestis.SolidState.CubicHolohedryConventionalCell
import Coelestis.SolidState.CubicCenteringSimilarity

/-!
# Existence and uniqueness of the cubic centring type (SS-11)

A conventional cubic cell realizes the lattice in doubly scaled Cartesian coordinates.
Any two such coordinate descriptions of the same lattice are related by the linear
similarity obtained by changing orthonormal frames and dividing the scales. Its
shortest shell determines the centring type. For a rank-three lattice with 48
isometries, the order-48 conventional-cell theorem supplies a realization.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- Realization of a cubic centring type in an orthonormal conventional frame with side length `a`.
The integer-coordinate grid uses half that length as its unit. -/
def CubicConventionalCentering (L : Submodule ℤ E3) (S : Set OrthoParity) : Prop :=
  (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
  ∃ (P : M3) (a : ℝ), P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < a ∧
    ∀ x y z : ℝ, cubicFramePoint P ((a / 2) * x) ((a / 2) * y) ((a / 2) * z) ∈ L ↔
      (x, y, z) ∈ cubicDoubledGrid S

private noncomputable def cubicVectorCoordinates : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv p := rfl
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' p q := by funext i; fin_cases i <;> rfl
  map_smul' a p := by funext i; fin_cases i <;> rfl

private noncomputable def orthogonalInverseCoordinates (P : M3)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  { Pᵀ.mulVecLin with
    invFun := fun v => P *ᵥ v
    left_inv := fun v => by
      change P *ᵥ (Pᵀ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP,
        Matrix.one_mulVec]
    right_inv := fun v => by
      change Pᵀ *ᵥ (P *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP,
        Matrix.one_mulVec] }

local notation "cartesianBasis" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private noncomputable def placeCubicCoordinates (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] E3 :=
  cubicVectorCoordinates.trans ((LinearEquiv.smulOfNeZero ℝ (Fin 3 → ℝ) (a / 2) (by positivity)).trans
    ((orthogonalInverseCoordinates P hP).trans (cartesianBasis).equivFun.symm))

private lemma placeCubicCoordinates_apply (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) (p : ℝ × ℝ × ℝ) :
    placeCubicCoordinates P a hP ha p =
      cubicFramePoint P ((a / 2) * p.1) ((a / 2) * p.2.1) ((a / 2) * p.2.2) := by
  change (cartesianBasis).equivFun.symm (Pᵀ *ᵥ ((a / 2) • cubicVectorCoordinates p)) =
    (cartesianBasis).equivFun.symm (Pᵀ *ᵥ ![(a / 2) * p.1, (a / 2) * p.2.1, (a / 2) * p.2.2])
  have he : (a / 2) • cubicVectorCoordinates p =
      ![(a / 2) * p.1, (a / 2) * p.2.1, (a / 2) * p.2.2] := by
    funext i
    fin_cases i <;> rfl
  rw [he]

private lemma placeCubicCoordinates_radius (P : M3) (a : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ha : 0 < a) (p : ℝ × ℝ × ℝ) :
    (cartesianBasis).equivFun (placeCubicCoordinates P a hP ha p) ⬝ᵥ
      (cartesianBasis).equivFun (placeCubicCoordinates P a hP ha p) =
      (a / 2) ^ 2 * cubicSquaredRadius p := by
  let o := cartesianBasis
  let v := (a / 2) • cubicVectorCoordinates p
  have he : o.equivFun (placeCubicCoordinates P a hP ha p) = Pᵀ *ᵥ v :=
    o.equivFun.apply_symm_apply _
  change o.equivFun (placeCubicCoordinates P a hP ha p) ⬝ᵥ
    o.equivFun (placeCubicCoordinates P a hP ha p) = _
  rw [he, ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hP, Matrix.one_mulVec]
  have hv : cubicVectorCoordinates p ⬝ᵥ cubicVectorCoordinates p = cubicSquaredRadius p := by
    change ![p.1, p.2.1, p.2.2] ⬝ᵥ ![p.1, p.2.1, p.2.2] = _
    simp [dotProduct, Fin.sum_univ_three, cubicSquaredRadius, pow_two]
  change ((a / 2) • cubicVectorCoordinates p) ⬝ᵥ ((a / 2) • cubicVectorCoordinates p) = _
  rw [smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul]
  ring

/-- Changing an orthonormal conventional frame and positive cell scale does not change the
centring type of a lattice. -/
theorem cubic_conventional_centering_unique (L : Submodule ℤ E3) (S T : Set OrthoParity)
    (hS : CubicConventionalCentering L S) (hT : CubicConventionalCentering L T) : S = T := by
  obtain ⟨hS, P, a, hP, ha, hGridP⟩ := hS
  obtain ⟨hT, Q, b, hQ, hb, hGridQ⟩ := hT
  by_contra hDifferent
  let f := placeCubicCoordinates P a hP ha
  let g := placeCubicCoordinates Q b hQ hb
  let e := f.trans g.symm
  have he (p : ℝ × ℝ × ℝ) : g (e p) = f p := g.apply_symm_apply _
  have hf (p : ℝ × ℝ × ℝ) : f p ∈ L ↔ p ∈ cubicDoubledGrid S := by
    change placeCubicCoordinates P a hP ha p ∈ L ↔ p ∈ cubicDoubledGrid S
    rw [placeCubicCoordinates_apply]
    exact hGridP p.1 p.2.1 p.2.2
  have hg (p : ℝ × ℝ × ℝ) : g p ∈ L ↔ p ∈ cubicDoubledGrid T := by
    change placeCubicCoordinates Q b hQ hb p ∈ L ↔ p ∈ cubicDoubledGrid T
    rw [placeCubicCoordinates_apply]
    exact hGridQ p.1 p.2.1 p.2.2
  have hImage : e '' cubicDoubledGrid S = cubicDoubledGrid T := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      apply (hg _).mp
      rw [he]
      exact (hf p).mpr hp
    · intro hq
      refine ⟨e.symm q, (hf _).mp ?_, e.apply_symm_apply q⟩
      rw [← he, e.apply_symm_apply]
      exact (hg q).mpr hq
  let s := (a / 2) ^ 2 / (b / 2) ^ 2
  have hPos : 0 < s := by dsimp [s]; positivity
  have hScale (p : ℝ × ℝ × ℝ) : cubicSquaredRadius (e p) = s * cubicSquaredRadius p := by
    have hEq : (b / 2) ^ 2 * cubicSquaredRadius (e p) = (a / 2) ^ 2 * cubicSquaredRadius p := by
      rw [← placeCubicCoordinates_radius Q b hQ hb, ← placeCubicCoordinates_radius P a hP ha]
      change (cartesianBasis).equivFun (g (e p)) ⬝ᵥ (cartesianBasis).equivFun (g (e p)) =
        (cartesianBasis).equivFun (f p) ⬝ᵥ (cartesianBasis).equivFun (f p)
      rw [he]
    have hDen : (b / 2) ^ 2 ≠ 0 := by positivity
    calc
      _ = ((b / 2) ^ 2)⁻¹ * ((b / 2) ^ 2 * cubicSquaredRadius (e p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hDen, one_mul]
      _ = _ := by rw [hEq]; dsimp [s]; ring
  exact cubic_centering_distinct_up_to_similarity S T hS hT hDifferent e s hPos hScale hImage

private def cubicScalarResidue (n : ℤ) : Fin 2 := if n % 2 = 0 then 0 else 1

private lemma cubicScalarResidue_split (n : ℤ) :
    (n : ℝ) = 2 * ((n / 2 : ℤ) + orthoHalf (cubicScalarResidue n)) := by
  by_cases h : n % 2 = 0
  · have hSplit : n = 2 * (n / 2) := by omega
    have hReal : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by exact_mod_cast hSplit
    simpa [cubicScalarResidue, h, orthoHalf] using hReal
  · have hSplit : n = 2 * (n / 2) + 1 := by omega
    have hReal : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hSplit
    rw [hReal, cubicScalarResidue, if_neg h, orthoHalf, if_neg (by decide : (1 : Fin 2) ≠ 0)]
    ring

private lemma cubicScalarResidue_join (n : ℤ) (u : Fin 2) :
    cubicScalarResidue (2 * n + u.val) = u ∧
      ((2 * n + u.val : ℤ) : ℝ) = 2 * ((n : ℝ) + orthoHalf u) := by
  fin_cases u
  · have h : (2 * n + 0) % 2 = 0 := by omega
    refine ⟨?_, ?_⟩
    · change (if (2 * n + 0) % 2 = 0 then (0 : Fin 2) else 1) = 0
      rw [if_pos h]
    · change ((2 * n + 0 : ℤ) : ℝ) = 2 * ((n : ℝ) + orthoHalf 0)
      norm_num [orthoHalf]
  · have h : (2 * n + 1) % 2 ≠ 0 := by omega
    refine ⟨?_, ?_⟩
    · change (if (2 * n + 1) % 2 = 0 then (0 : Fin 2) else 1) = 1
      rw [if_neg h]
    · change ((2 * n + 1 : ℤ) : ℝ) = 2 * ((n : ℝ) + orthoHalf 1)
      norm_num [orthoHalf]
      ring

private lemma mem_cubicDoubledGrid_iff (S : Set OrthoParity) (x y z : ℝ) :
    (x, y, z) ∈ cubicDoubledGrid S ↔
      ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
        x = 2 * (i + orthoHalf u.1) ∧ y = 2 * (j + orthoHalf u.2.1) ∧
        z = 2 * (k + orthoHalf u.2.2) := by
  constructor
  · rintro ⟨p, hp, he⟩
    have hx : (p.1 : ℝ) = x := congrArg Prod.fst he
    have hy : (p.2.1 : ℝ) = y := congrArg (fun q => q.2.1) he
    have hz : (p.2.2 : ℝ) = z := congrArg (fun q => q.2.2) he
    exact ⟨p.1 / 2, p.2.1 / 2, p.2.2 / 2, cubicCoordinateResidues p, hp,
      hx.symm.trans (cubicScalarResidue_split p.1), hy.symm.trans (cubicScalarResidue_split p.2.1),
      hz.symm.trans (cubicScalarResidue_split p.2.2)⟩
  · rintro ⟨i, j, k, u, hu, hx, hy, hz⟩
    obtain ⟨hi, hi'⟩ := cubicScalarResidue_join i u.1
    obtain ⟨hj, hj'⟩ := cubicScalarResidue_join j u.2.1
    obtain ⟨hk, hk'⟩ := cubicScalarResidue_join k u.2.2
    refine ⟨(2 * i + u.1.val, 2 * j + u.2.1.val, 2 * k + u.2.2.val), ?_, ?_⟩
    · change (cubicScalarResidue (2 * i + u.1.val), cubicScalarResidue (2 * j + u.2.1.val),
        cubicScalarResidue (2 * k + u.2.2.val)) ∈ S
      rwa [hi, hj, hk]
    · exact Prod.ext (hi'.trans hx.symm) (Prod.ext (hj'.trans hy.symm) (hk'.trans hz.symm))

private lemma scale_cubic_coordinate_iff (a x t : ℝ) (ha : 0 < a) :
    (a / 2) * x = a * t ↔ x = 2 * t := by
  constructor
  · intro he
    apply mul_left_cancel₀ (ne_of_gt ha)
    calc
      a * x = 2 * ((a / 2) * x) := by ring
      _ = 2 * (a * t) := by rw [he]
      _ = a * (2 * t) := by ring
  · rintro rfl
    ring

/-- A rank-three lattice with 48 isometries realizes exactly one of P, I and F. -/
theorem cubic_conventional_centering_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 48) :
    ∃! S : Set OrthoParity, CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S := by
  obtain ⟨P, a, S, hP, ha, _, hS, hGrid⟩ := cubic_cell_of_lattice_isometry_card b hCard
  have hRealize : CubicConventionalCentering (Submodule.span ℤ (Set.range b)) S := by
    refine ⟨hS, P, a, hP, ha, fun x y z => ?_⟩
    simp only [hGrid, mem_cubicDoubledGrid_iff, scale_cubic_coordinate_iff a _ _ ha]
  exact ⟨S, hRealize, fun T hT => cubic_conventional_centering_unique _ T S hT hRealize⟩

end Coelestis.SolidState
