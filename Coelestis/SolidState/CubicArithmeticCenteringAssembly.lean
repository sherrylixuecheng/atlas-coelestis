import Coelestis.SolidState.CubicCenteringSimilarity
import Coelestis.SolidState.CrystallographicPointGroups

/-!
# Arithmetic distinctness of cubic centring (SS-11)

A real linear change of frame conjugating the full cubic point group to
itself is a similarity. Its pulled-back Gram matrix is invariant under the
diagonal sign changes and coordinate permutations. Two sign changes
annihilate the off-diagonal entries, and two swaps equalize the diagonal
entries. Consequently a lattice map that intertwines the full groups cannot
identify primitive, body-centred or face-centred cubic grids, by their
shortest-shell invariant.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "Triple" => (ℝ × ℝ × ℝ)

/-- Apply a Cartesian change-of-frame matrix to a conventional coordinate triple. -/
def cubicMatrixPoint (A : M3) (x : Triple) : Triple :=
  let v := A *ᵥ ![x.1, x.2.1, x.2.2]
  (v 0, v 1, v 2)

private def flipX : Z3 := !![-1,0,0; 0,1,0; 0,0,1]
private def flipY : Z3 := !![1,0,0; 0,-1,0; 0,0,1]
private def swapXY : Z3 := !![0,1,0; 1,0,0; 0,0,1]
private def swapYZ : Z3 := !![1,0,0; 0,0,1; 0,1,0]

private lemma cubic_table_mem (R : Z3) (hR : R ∈ cpgElems 31) :
    cpgCast R ∈ cpgRealSet 31 := by
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  refine ⟨R, Finset.mem_coe.mpr (List.mem_toFinset.mpr hR), ?_⟩
  rw [show cpgIsHex 31 = false by decide +kernel]
  change (1 : M3) * cpgCast R * (1 : M3)⁻¹ = cpgCast R
  simp

private lemma cubic_gram_invariant (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 31 = cpgRealSet 31)
    (R : M3) (hR : R ∈ cpgRealSet 31) :
    Rᵀ * (Aᵀ * A) * R = Aᵀ * A := by
  let Q := A * R * A⁻¹
  have hQ : Q ∈ cpgRealSet 31 := by
    rw [← hConj]
    exact ⟨R, hR, rfl⟩
  have hQtQ := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (cpgRealSet_orthogonal 31 Q hQ)
  have hQA : Q * A = A * R := by
    dsimp only [Q]
    rw [Matrix.mul_assoc (A * R), Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
  calc
    Rᵀ * (Aᵀ * A) * R = (A * R)ᵀ * (A * R) := by
      rw [Matrix.transpose_mul]
      noncomm_ring
    _ = (Q * A)ᵀ * (Q * A) := by rw [hQA]
    _ = Aᵀ * (Qᵀ * Q) * A := by
      rw [Matrix.transpose_mul]
      noncomm_ring
    _ = Aᵀ * A := by rw [hQtQ, Matrix.mul_one]

private lemma cubic_gram_scalar (K : M3)
    (hX : (cpgCast flipX)ᵀ * K * cpgCast flipX = K)
    (hY : (cpgCast flipY)ᵀ * K * cpgCast flipY = K)
    (hXY : (cpgCast swapXY)ᵀ * K * cpgCast swapXY = K)
    (hYZ : (cpgCast swapYZ)ᵀ * K * cpgCast swapYZ = K) :
    K = K 0 0 • (1 : M3) := by
  have h11 := congrArg (fun R : M3 => R 0 0) hXY
  have h22 := congrArg (fun R : M3 => R 1 1) hYZ
  norm_num [cpgCast, swapXY, swapYZ, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three] at h11 h22
  have h22' : K 2 2 = K 0 0 := h22.trans h11
  have h01 : K 0 1 = 0 := by
    have h := congrArg (fun R : M3 => R 0 1) hX
    norm_num [cpgCast, flipX, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  have h02 : K 0 2 = 0 := by
    have h := congrArg (fun R : M3 => R 0 2) hX
    norm_num [cpgCast, flipX, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  have h10 : K 1 0 = 0 := by
    have h := congrArg (fun R : M3 => R 1 0) hX
    norm_num [cpgCast, flipX, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  have h12 : K 1 2 = 0 := by
    have h := congrArg (fun R : M3 => R 1 2) hY
    norm_num [cpgCast, flipY, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  have h20 : K 2 0 = 0 := by
    have h := congrArg (fun R : M3 => R 2 0) hX
    norm_num [cpgCast, flipX, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  have h21 : K 2 1 = 0 := by
    have h := congrArg (fun R : M3 => R 2 1) hY
    norm_num [cpgCast, flipY, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, h11, h22',
      h01, h02, h10, h12, h20, h21]

/-- A real linear conjugacy of the full cubic holohedry preserves the Euclidean
metric up to a positive scalar. -/
theorem cubic_point_group_normalizer_similarity (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 31 = cpgRealSet 31) :
    ∃ s > (0 : ℝ), Aᵀ * A = s • (1 : M3) := by
  let K := Aᵀ * A
  have hGram := cubic_gram_invariant A hA hConj
  have hEq : K = K 0 0 • (1 : M3) :=
    cubic_gram_scalar K (hGram _ (cubic_table_mem flipX (by decide +kernel)))
      (hGram _ (cubic_table_mem flipY (by decide +kernel)))
      (hGram _ (cubic_table_mem swapXY (by decide +kernel)))
      (hGram _ (cubic_table_mem swapYZ (by decide +kernel)))
  have hNonneg : 0 ≤ K 0 0 := by
    change 0 ≤ (Aᵀ * A) 0 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (A i 0)
  have hNonzero : K 0 0 ≠ 0 := by
    intro he
    have hK := hEq
    rw [he, zero_smul] at hK
    have hUnit : IsUnit K.det := by
      change IsUnit ((Aᵀ * A).det)
      rw [Matrix.det_mul, Matrix.det_transpose]
      exact hA.mul hA
    rw [hK, Matrix.det_zero] at hUnit
    exact not_isUnit_zero hUnit
  exact ⟨K 0 0, lt_of_le_of_ne hNonneg hNonzero.symm, hEq⟩

private def cubicCoordinates : Triple ≃ₗ[ℝ] V3 where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := funext fun i => by fin_cases i <;> rfl
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl

private noncomputable def matrixLinearEquiv (A : M3) (hA : IsUnit A.det) : V3 ≃ₗ[ℝ] V3 :=
  { A.mulVecLin with
    invFun := fun v => A⁻¹ *ᵥ v
    left_inv := fun v => by
      change A⁻¹ *ᵥ (A *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
    right_inv := fun v => by
      change A *ᵥ (A⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec] }

private lemma cubicCoordinates_radius (p : Triple) :
    cubicCoordinates p ⬝ᵥ cubicCoordinates p = cubicSquaredRadius p := by
  change ![p.1, p.2.1, p.2.2] ⬝ᵥ ![p.1, p.2.1, p.2.2] = _
  simp [dotProduct, Fin.sum_univ_three, cubicSquaredRadius, pow_two]

/-- An arithmetic change of cubic coordinates carries the lattice and conjugates its
entire cubic point group. Such a change preserves the P, I, or F centring type. -/
theorem cubic_arithmetic_centering_eq (S T : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (hT : T = orthoP ∨ T = orthoI ∨ T = orthoF)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 31 = cpgRealSet 31)
    (hGrid : cubicMatrixPoint A '' cubicDoubledGrid S = cubicDoubledGrid T) :
    S = T := by
  by_contra hne
  obtain ⟨s, hs, hGram⟩ := cubic_point_group_normalizer_similarity A hA hConj
  let e := cubicCoordinates.trans ((matrixLinearEquiv A hA).trans cubicCoordinates.symm)
  have he (p : Triple) : e p = cubicMatrixPoint A p := rfl
  have hScale (p : Triple) : cubicSquaredRadius (e p) = s * cubicSquaredRadius p := by
    have hCoords : cubicCoordinates (e p) = A *ᵥ cubicCoordinates p :=
      cubicCoordinates.apply_symm_apply _
    rw [← cubicCoordinates_radius (e p), ← cubicCoordinates_radius p, hCoords,
      ← Matrix.dotProduct_transpose_mulVec,
      Matrix.mulVec_mulVec, hGram, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  exact cubic_centering_distinct_up_to_similarity S T hS hT hne e s hs hScale
    (by simpa only [he] using hGrid)

end Coelestis.SolidState
