import Coelestis.Plasma.MaterialSurfaceFlux
import Mathlib

/-!
# PL-06 · Flux pullback for a differentiable material patch

Parametrize the initial surface by two labels. Compose it with the
material map and obtain both transported tangents by the Fréchet chain
rule. The magnetic Cauchy formula supplies the inverse Jacobian
factor in the first determinant column, which is canceled by the
determinant of the deformation. This proves the pullback identity
without assuming independent differential equations for the tangents.
The smooth ideal MHD flow and the Cauchy transport law are inputs.
-/

set_option autoImplicit false
open Matrix
open scoped BigOperators Matrix

namespace Coelestis.Plasma

noncomputable def patchDeformationMatrix
    (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => L (Pi.single j 1) i)

theorem patch_deformation_mulVec (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    patchDeformationMatrix L *ᵥ v = L v := by
  have hv : (∑ j : Fin 3, v j • (Pi.single j 1 : Fin 3 → ℝ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  have h := congrArg L hv
  simp only [map_sum, map_smul] at h
  rw [← h]
  ext i
  simp only [patchDeformationMatrix, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem material_patch_flux_pullback
    (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X : (ℝ × ℝ) → (Fin 3 → ℝ))
    (z : ℝ × ℝ) (F : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))
    (D : (ℝ × ℝ) →L[ℝ] (Fin 3 → ℝ))
    (hΦ : HasFDerivAt Φ F (X z)) (hX : HasFDerivAt X D z)
    (B B₀ : Fin 3 → ℝ) (hdet : (patchDeformationMatrix F).det ≠ 0)
    (hB : B = (patchDeformationMatrix F).det⁻¹ • F B₀) :
    HasFDerivAt (Φ ∘ X) (F.comp D) z ∧
      (materialFluxFrame B ((F.comp D) (1, 0)) ((F.comp D) (0, 1))).det =
      (materialFluxFrame B₀ (D (1, 0)) (D (0, 1))).det := by
  refine ⟨hΦ.comp z hX, ?_⟩
  let A := patchDeformationMatrix F
  let Q := materialFluxFrame B₀ (D (1, 0)) (D (0, 1))
  have hcols : materialFluxFrame B ((F.comp D) (1, 0)) ((F.comp D) (0, 1)) =
      (A * Q).updateCol 0 (A.det⁻¹ • (A *ᵥ B₀)) := by
    ext i j
    fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, materialFluxFrame, hB, A, Q,
        patch_deformation_mulVec, Matrix.updateCol, Fin.sum_univ_three]
    · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : Fin 3 → ℝ => v i) (patch_deformation_mulVec F (D (1, 0))).symm
    · simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg (fun v : Fin 3 → ℝ => v i) (patch_deformation_mulVec F (D (0, 1))).symm
  have hcol : (A * Q).updateCol 0 (A *ᵥ B₀) = A * Q := by
    ext i j
    by_cases hj : j = 0
    · subst j
      simp [Matrix.updateCol, Matrix.mul_apply, Matrix.mulVec, dotProduct, Q, materialFluxFrame]
    · simp [Matrix.updateCol, hj]
  rw [hcols, Matrix.det_updateCol_smul, hcol, Matrix.det_mul, ← mul_assoc,
    inv_mul_cancel₀ hdet, one_mul]

end Coelestis.Plasma
