import CoelestisStatements.Plasma.MaterialSurfaceFlux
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
  sorry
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
  sorry
end Coelestis.Plasma
