import Coelestis.SolidState.ConventionalMatrixFrameAlignmentAssembly
import Coelestis.SolidState.OrthorhombicConventionalCellAssembly
import Coelestis.SolidState.OrthorhombicConverseRealizationAssembly

/-!
# Actual orthorhombic arithmetic classification (SS-11)

The full Cartesian `mmm` table is the diagonal sign group. Normalizing a
physical conventional frame by its three primitive periods preserves this
group because diagonal coordinate scalings commute with all sign changes.
Any base-centred orientation can then be put into the standard C
presentation by cycling the axes. The four canonical point sets give
exactly the four orthorhombic arithmetic types for actual lattices.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Parity" => (Fin 3 → Fin 2)
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

/-- A physical normalized orthorhombic model with the complete diagonal sign action.
Indices 0, 1, 2 and 3 are the standard P, I, F and C representatives. -/
def ActualOrthorhombicArithmeticModel (L : Submodule ℤ E3) (k : Fin 4) : Prop :=
  ∃ F : V3 ≃ₗ[ℝ] E3, F '' orthoNormalizedGrid (orthoStandardCenters k) = (L : Set E3) ∧
    conjugatedLatticeAction F '' Set.range orthoSign = actualLatticeActions L

private def orthoSignMatrix (s : Fin 3 → Bool) : Z3 :=
  Matrix.diagonal fun i => if s i then -1 else 1

private lemma ortho_sign_matrix_cast (s : Fin 3 → Bool) :
    cpgCast (orthoSignMatrix s) = Matrix.diagonal fun i => (if s i then -1 else 1 : ℝ) := by
  ext i j
  by_cases hij : i = j <;> simp [orthoSignMatrix, cpgCast_apply, hij]

private lemma mmm_table_eq :
    cpgRealSet 7 = Set.range (fun s => cpgCast (orthoSignMatrix s)) := by
  have hHex : cpgIsHex 7 = false := by decide +kernel
  have hEmbed (R : Z3) : cpgEmbed (cpgIsHex 7) R = cpgCast R := by simp [cpgEmbed, hHex, cpgBasis]
  have hAll : (cpgElems 7).all (fun R => decide (∃ s : Fin 3 → Bool, orthoSignMatrix s = R)) = true := by
    decide +kernel
  have hSigns : ∀ s : Fin 3 → Bool, orthoSignMatrix s ∈ cpgElems 7 := by decide +kernel
  rw [cpgRealSet, cpgRealFinset, Finset.coe_image]
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨s, hs⟩ := of_decide_eq_true (List.all_eq_true.mp hAll Q (List.mem_toFinset.mp hQ))
    exact ⟨s, (congrArg cpgCast hs).trans (hEmbed Q).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨orthoSignMatrix s, List.mem_toFinset.mpr (hSigns s), hEmbed _⟩

private lemma mmm_matrix_actions : matrixLatticeActions (cpgRealSet 7) = Set.range orthoSign := by
  have hAct (s : Fin 3 → Bool) (x : V3) : cpgCast (orthoSignMatrix s) *ᵥ x = orthoSign s x := by
    rw [ortho_sign_matrix_cast]
    funext i
    rw [Matrix.mulVec_diagonal]
    cases hs : s i <;> simp [orthoSign, hs]
  rw [mmm_table_eq]
  ext f
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, funext fun x => (hAct s x).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨cpgCast (orthoSignMatrix s), ⟨s, rfl⟩, funext (hAct s)⟩

private lemma mmm_diagonal_normalizes (d : V3) (hD : IsUnit (Matrix.diagonal d).det) :
    (fun R : M3 => Matrix.diagonal d * R * (Matrix.diagonal d)⁻¹) '' cpgRealSet 7 = cpgRealSet 7 := by
  have hFix (R : M3) (hR : R ∈ cpgRealSet 7) :
      Matrix.diagonal d * R * (Matrix.diagonal d)⁻¹ = R := by
    obtain ⟨s, rfl⟩ := mmm_table_eq ▸ hR
    have hComm : Matrix.diagonal d * cpgCast (orthoSignMatrix s) =
        cpgCast (orthoSignMatrix s) * Matrix.diagonal d := by
      rw [ortho_sign_matrix_cast, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    rw [hComm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD, Matrix.mul_one]
  ext R
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    change Matrix.diagonal d * Q * (Matrix.diagonal d)⁻¹ ∈ cpgRealSet 7
    rwa [hFix _ hQ]
  · intro hR
    exact ⟨R, hR, hFix R hR⟩

private def orthoCyclePerm : Equiv.Perm (Fin 3) where
  toFun := ![2, 0, 1]
  invFun := ![1, 2, 0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma ortho_cycle_reindex (S : Set OrthoParity) :
    (fun x : Parity => x ∘ orthoCyclePerm.symm) '' (orthoIndexedResidue '' S) =
      orthoIndexedResidue '' (orthoCycle '' S) := by
  have h (u : OrthoParity) : orthoIndexedResidue u ∘ orthoCyclePerm.symm =
      orthoIndexedResidue (orthoCycle u) := by
    funext i
    fin_cases i <;> rfl
  simp only [Set.image_image, h]

private lemma ortho_cycle_two_reindex (S : Set OrthoParity) :
    (fun x : Parity => x ∘ (orthoCyclePerm.trans orthoCyclePerm).symm) '' (orthoIndexedResidue '' S) =
      orthoIndexedResidue '' (orthoCycle '' (orthoCycle '' S)) := by
  rw [← ortho_cycle_reindex, ← ortho_cycle_reindex]
  simp only [Set.image_image] <;> rfl

private lemma ortho_standard_reindex (S : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨ orthoCycle '' S = orthoC ∨
      orthoCycle '' (orthoCycle '' S) = orthoC) :
    ∃ (k : Fin 4) (σ : Equiv.Perm (Fin 3)),
      (fun x : Parity => x ∘ σ.symm) '' (orthoIndexedResidue '' S) = orthoStandardCenters k := by
  rcases hS with rfl | rfl | rfl | rfl | hC | hC
  · exact ⟨0, Equiv.refl _, Set.image_id' _⟩
  · exact ⟨1, Equiv.refl _, Set.image_id' _⟩
  · exact ⟨2, Equiv.refl _, Set.image_id' _⟩
  · exact ⟨3, Equiv.refl _, Set.image_id' _⟩
  · refine ⟨3, orthoCyclePerm, ?_⟩
    rw [ortho_cycle_reindex, hC]
    rfl
  · refine ⟨3, orthoCyclePerm.trans orthoCyclePerm, ?_⟩
    rw [ortho_cycle_two_reindex, hC]
    rfl

private lemma ortho_model_reindex (L : Submodule ℤ E3) (F : V3 ≃ₗ[ℝ] E3)
    (S T : Set Parity) (hGrid : F '' orthoNormalizedGrid S = (L : Set E3))
    (hGroup : conjugatedLatticeAction F '' Set.range orthoSign = actualLatticeActions L)
    (h : OrthoArithmeticEquiv S T) :
    ∃ F' : V3 ≃ₗ[ℝ] E3, F' '' orthoNormalizedGrid T = (L : Set E3) ∧
      conjugatedLatticeAction F' '' Set.range orthoSign = actualLatticeActions L := by
  obtain ⟨e, he, heG⟩ := h
  let u := e.symm.trans F
  refine ⟨u, ?_, ?_⟩
  · rw [← he, Set.image_image]
    simp only [u, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hGrid]
  · have hAct : conjugatedLatticeAction u ∘ conjugatedLatticeAction e = conjugatedLatticeAction F := by
      funext g x
      simp [u, conjugatedLatticeAction]
    change conjugatedLatticeAction u '' Set.range orthoSign = actualLatticeActions L
    rw [← heG, Set.image_image]
    change (conjugatedLatticeAction u ∘ conjugatedLatticeAction e) '' Set.range orthoSign =
      actualLatticeActions L
    rw [hAct, hGroup]

/-- Every actual lattice of holohedry order eight has a fully aligned canonical
orthorhombic arithmetic model. The full action is aligned in the same frame
that specifies its conventional lattice points. -/
theorem actual_orthorhombic_arithmetic_model_of_order8 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃ k : Fin 4, ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨P, a, d, c, S, hP, hTable, ha, hd, hc, hS, hGrid⟩ :=
    orthorhombic_conventional_cell_of_order8 b hCard
  let D := Matrix.diagonal ![a, d, c]
  have hDetD : IsUnit D.det := by
    apply isUnit_iff_ne_zero.mpr
    simp [D, Matrix.det_diagonal, Fin.prod_univ_three, ha.ne', hd.ne', hc.ne']
  have hPtP := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hDetP : IsUnit Pᵀ.det := IsUnit.of_mul_eq_one P.det (by
    rw [← Matrix.det_mul, hPtP, Matrix.det_one])
  have hDet : IsUnit (Pᵀ * D).det := by rw [Matrix.det_mul]; exact hDetP.mul hDetD
  let F := (Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) (Pᵀ * D) hDet).trans (cartesian).equivFun.symm
  have hF (x : V3) : F x = (cartesian).equivFun.symm (Pᵀ *ᵥ (D *ᵥ x)) := by
    change (cartesian).equivFun.symm
      ((Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) (Pᵀ * D)) x) = _
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply', Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  have hGroup : conjugatedLatticeAction F '' Set.range orthoSign = actualLatticeActions L := by
    rw [← mmm_matrix_actions]
    exact conventional_matrix_frame_actions L P D hP hDetD _ hTable
      (mmm_diagonal_normalizes _ hDetD) F hF
  have hFPoint (v : V3) : F v = cubicFramePoint P (a * v 0) (d * v 1) (c * v 2) := by
    rw [hF]
    have he : D *ᵥ v = ![a * v 0, d * v 1, c * v 2] := by
      change Matrix.diagonal ![a, d, c] *ᵥ v = _
      funext i
      rw [Matrix.mulVec_diagonal]
      fin_cases i <;> rfl
    rw [he]
    rfl
  have hPoints : F '' orthoNormalizedGrid (orthoIndexedResidue '' S) = (L : Set E3) := by
    ext x
    constructor
    · rintro ⟨v, ⟨n, _, ⟨u, hu, rfl⟩, h⟩, rfl⟩
      rw [hFPoint]
      exact (hGrid (v 0) (v 1) (v 2)).mpr ⟨n 0, n 1, n 2, u, hu, h 0, h 1, h 2⟩
    · intro hx
      obtain ⟨v, rfl⟩ := F.surjective x
      rw [hFPoint] at hx
      obtain ⟨i, j, k, u, hu, h0, h1, h2⟩ := (hGrid (v 0) (v 1) (v 2)).mp hx
      refine ⟨v, ⟨![i, j, k], orthoIndexedResidue u, ⟨u, hu, rfl⟩, ?_⟩, rfl⟩
      intro l
      fin_cases l
      · exact h0
      · exact h1
      · exact h2
  obtain ⟨k, σ, hσ⟩ := ortho_standard_reindex S hS
  exact ⟨k, ortho_model_reindex L F _ _ hPoints hGroup
    (orthorhombic_arithmetic_centering_of_perm _ _ σ hσ)⟩

/-- Two actual orthorhombic lattices in canonical arithmetic models are
arithmetically equivalent precisely when their four centring labels agree. -/
theorem actual_orthorhombic_arithmetic_iff_model (L K : Submodule ℤ E3) (i j : Fin 4)
    (hL : ActualOrthorhombicArithmeticModel L i) (hK : ActualOrthorhombicArithmeticModel K j) :
    ActualLatticeArithmeticEquiv L K ↔ i = j := by
  obtain ⟨p, hp, hP⟩ := hL
  obtain ⟨q, hq, hQ⟩ := hK
  exact (actual_lattice_arithmetic_equiv_in_frames L K p q _ _ _ _ hp hq hP hQ).trans
    (orthorhombic_standard_centerings_arithmetic_iff i j)

/-- The canonical arithmetic label of an actual order-eight lattice is unique. -/
theorem actual_orthorhombic_arithmetic_model_existsUnique (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 8) :
    ∃! k : Fin 4, ActualOrthorhombicArithmeticModel (Submodule.span ℤ (Set.range b)) k := by
  let L := Submodule.span ℤ (Set.range b)
  obtain ⟨k, hk⟩ := actual_orthorhombic_arithmetic_model_of_order8 b hCard
  refine ⟨k, hk, fun j hj => (actual_orthorhombic_arithmetic_iff_model L L j k hj hk).mp ?_⟩
  refine ⟨LinearEquiv.refl ℝ E3, Set.image_id _, ?_⟩
  have hId : conjugatedLatticeAction (LinearEquiv.refl ℝ E3) = id := rfl
  rw [hId, Set.image_id]

end Coelestis.SolidState
