import CoelestisStatements.ContinuumMechanics.ReynoldsFlowMap
import CoelestisStatements.Plasma.InductionMaterialStretching
import CoelestisStatements.Plasma.MaterialPatchPullback

/-!
# PL-06 · Flux conservation from the ideal induction equation

For a smooth material flow, both tangents of the transported parametrization
are obtained by differentiating that parametrization in its labels. They
satisfy the same deformation evolution. The Eulerian solenoidal induction
equation gives the material derivative of the field, so the signed flux
density and its parameter integral are constant. The theorem assumes a
smooth flow and a chosen parametrized surface. It treats the magnetic
flux law; the mass, momentum and total energy laws are separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Coelestis.ContinuumMechanics MeasureTheory Matrix
open scoped Matrix BigOperators

/-- The cross-product gradient written using the Cartesian derivative matrices. -/
theorem induction_cross_fderiv_matrix
    (u B : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hu : DifferentiableAt ℝ u x) (hB : DifferentiableAt ℝ B x) :
    patchDeformationMatrix (fderiv ℝ (fun y => u y ⨯₃ B y) x) =
      inductionCrossGradient (u x) (B x)
        (patchDeformationMatrix (fderiv ℝ u x))
        (patchDeformationMatrix (fderiv ℝ B x)) := by
  sorry

/-- Alfvén's flux theorem on smooth material parametrizations, with the
Eulerian induction and solenoidal equations as field hypotheses. -/
theorem ideal_mhd_flux_of_smooth_flow
    (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX : ContDiff ℝ 2 X) (hu : ∀ t, Differentiable ℝ (u t))
    (hB : Differentiable ℝ B)
    (hflow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (hdiv : ∀ t x, (patchDeformationMatrix (fderiv ℝ (fun y => B (t, y)) x)).trace = 0)
    (hInd : ∀ t x, fderiv ℝ B (t, x) (1, 0) =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u t y ⨯₃ B (t, y)) x)))
    (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame (B (t, X (t, S z)))
      (fderiv ℝ (fun w => X (t, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (t, S w)) z (0, 1))).det ∂m) =
    ∫ z, (materialFluxFrame (B (s, X (s, S z)))
      (fderiv ℝ (fun w => X (s, S w)) z (1, 0))
      (fderiv ℝ (fun w => X (s, S w)) z (0, 1))).det ∂m := by
  sorry

end Coelestis.Plasma
