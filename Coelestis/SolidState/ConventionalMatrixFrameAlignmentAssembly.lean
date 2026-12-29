import Coelestis.SolidState.IntegralArithmeticConjugacyAssembly
import Coelestis.SolidState.CubicHolohedryConventionalCell

/-!
# Full conventional frame action alignment (SS-11)

The Cartesian holohedry table determines the actual isometry action. Starting
from a frame that orthogonally conjugates that table to a standard matrix
representative, an additional real coordinate change yields the same
normalized full actions whenever it normalizes the standard table. This
allows conventional basis lengths and oblique in-plane coordinates to be
included in the physical frame without changing its prescribed group.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "cartesian" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

private lemma aligned_action_trans {V W U : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (e : V ≃ₗ[ℝ] W) (f : W ≃ₗ[ℝ] U) :
    conjugatedLatticeAction (e.trans f) = conjugatedLatticeAction f ∘ conjugatedLatticeAction e := by
  funext g x
  rfl

private lemma coordinates_action_conj (e : V3 ≃ₗ[ℝ] V3) (A B : M3)
    (hA : ∀ x, e x = A *ᵥ x) (hB : ∀ x, e.symm x = B *ᵥ x) (G : Set M3) :
    conjugatedLatticeAction e '' matrixLatticeActions G =
      matrixLatticeActions ((fun R : M3 => A * R * B) '' G) := by
  rw [matrixLatticeActions, matrixLatticeActions, Set.image_image, Set.image_image]
  congr 1
  funext R x
  change e (R *ᵥ e.symm x) = (A * R * B) *ᵥ x
  rw [hA, hB, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma cartesian_frame_actions (L : Submodule ℤ E3) :
    conjugatedLatticeAction (cartesian).equivFun.symm ''
      matrixLatticeActions (latticeIsometryCartesianSet L) = actualLatticeActions L := by
  let F := (cartesian).equivFun.symm
  let M (f : LatticeIsometry L) := LinearMap.toMatrix cartesian cartesian f.val.toLinearMap
  have hM (f : LatticeIsometry L) (u : V3) : M f *ᵥ u = F.symm (f.val.toLinearMap (F u)) := by
    have h := LinearMap.toMatrix_mulVec_repr cartesian cartesian f.val.toLinearMap (F u)
    change M f *ᵥ u = (cartesian).equivFun (f.val.toLinearMap (F u))
    simpa only [M, ← Module.Basis.equivFun_apply, F, LinearEquiv.apply_symm_apply] using h
  have he (f : LatticeIsometry L) :
      conjugatedLatticeAction F (fun x : V3 => M f *ᵥ x) = (f.val : E3 → E3) := by
    funext x
    change F (M f *ᵥ F.symm x) = f.val.toLinearMap x
    simp only [hM, F.apply_symm_apply]
  ext g
  constructor
  · rintro ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, rfl⟩
    exact ⟨f, (he f).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun x : V3 => M f *ᵥ x, ⟨M f, ⟨f, rfl⟩, rfl⟩, he f⟩

private lemma matrix_coordinate_equiv_exists (A : M3) (hA : IsUnit A.det) :
    ∃ e : V3 ≃ₗ[ℝ] V3, (∀ x, e x = A *ᵥ x) ∧ (∀ x, e.symm x = A⁻¹ *ᵥ x) := by
  let e := Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 3)) A hA
  have he (x : V3) : e x = A *ᵥ x := by
    change (Matrix.toLin (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) A) x = A *ᵥ x
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    rfl
  refine ⟨e, he, fun x => e.injective ?_⟩
  rw [e.apply_symm_apply, he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]

/-- An actual Cartesian holohedry transported through its table frame and a
table-normalizing conventional coordinate change has exactly the prescribed full actions. -/
theorem conventional_matrix_frame_actions (L : Submodule ℤ E3) (P A : M3)
    (hP : P ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hA : IsUnit A.det) (G : Set M3)
    (hTable : G = (fun R : M3 => P * R * Pᵀ) '' latticeIsometryCartesianSet L)
    (hNorm : (fun R : M3 => A * R * A⁻¹) '' G = G)
    (F : V3 ≃ₗ[ℝ] E3)
    (hF : ∀ x : V3, F x = (cartesian).equivFun.symm (Pᵀ *ᵥ (A *ᵥ x))) :
    conjugatedLatticeAction F '' matrixLatticeActions G = actualLatticeActions L := by
  have hPtP := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hP
  have hDetP : IsUnit (Pᵀ).det := IsUnit.of_mul_eq_one P.det (by
    rw [← Matrix.det_mul, hPtP, Matrix.det_one])
  obtain ⟨a, ha, haInv⟩ := matrix_coordinate_equiv_exists A hA
  obtain ⟨p, hp, hpInv⟩ := matrix_coordinate_equiv_exists Pᵀ hDetP
  have hpInv' (x : V3) : p.symm x = P *ᵥ x := by
    rw [hpInv, Matrix.inv_eq_right_inv hPtP]
  let o := (cartesian).equivFun.symm
  have hFe : F = a.trans (p.trans o) := by
    apply LinearEquiv.ext
    intro x
    change F x = o (p (a x))
    rw [hF, ha, hp]
  have hAG : conjugatedLatticeAction a '' matrixLatticeActions G = matrixLatticeActions G := by
    rw [coordinates_action_conj a A A⁻¹ ha haInv G, hNorm]
  have hPG : conjugatedLatticeAction p '' matrixLatticeActions G =
      matrixLatticeActions (latticeIsometryCartesianSet L) := by
    rw [coordinates_action_conj p Pᵀ P hp hpInv' G, hTable, Set.image_image]
    have he (R : M3) : Pᵀ * (P * R * Pᵀ) * P = R := by
      calc
        _ = (Pᵀ * P) * R * (Pᵀ * P) := by noncomm_ring
        _ = R := by rw [hPtP, Matrix.one_mul, Matrix.mul_one]
    simp only [he, Set.image_id']
  calc
    _ = conjugatedLatticeAction o '' (conjugatedLatticeAction p ''
        (conjugatedLatticeAction a '' matrixLatticeActions G)) := by
      simp only [hFe, aligned_action_trans, Set.image_image, Function.comp_def]
    _ = _ := by rw [hAG, hPG]; exact cartesian_frame_actions L

end Coelestis.SolidState
