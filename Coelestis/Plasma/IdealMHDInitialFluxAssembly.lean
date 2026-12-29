import Coelestis.Plasma.IdealMHDDivergencePropagation
import Coelestis.Plasma.IdealMHDMaterialFlux

/-!
# PL-06 · Alfvén flux conservation from initial solenoidality

Let a smooth material flow follow the velocity and let the magnetic field
satisfy the classical curl-form ideal induction equation. If its divergence
vanishes on one time slice, the signed magnetic flux through any transported
differentiable parametrization agrees at any two times.

The magnetic field is jointly C² and the induction flux is spatially C².
The divergence propagation theorem supplies the all-time solenoidality
required by the existing material flux theorem. Both use the same Cartesian
derivatives, expressed as component derivatives and as a gradient matrix.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Coelestis.ContinuumMechanics MeasureTheory Matrix
open scoped Matrix BigOperators

/-- For classical ideal induction, one initial divergence constraint suffices
for the frozen-in flux law at every pair of times. -/
theorem ideal_mhd_flux_of_initial_solenoidality
    (X : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (B : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hX : ContDiff ℝ 2 X) (hu : ∀ t, Differentiable ℝ (u t))
    (hB : ContDiff ℝ 2 B)
    (hFlux : ∀ t, ContDiff ℝ 2 (fun y => u t y ⨯₃ B (t, y)))
    (hFlow : ∀ t a, fderiv ℝ X (t, a) (1, 0) = u t (X (t, a)))
    (s₀ : ℝ)
    (hInitial : ∀ x, (patchDeformationMatrix (fderiv ℝ (fun y => B (s₀, y)) x)).trace = 0)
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
  have hPartial (V : (Fin 3 → ℝ) → Fin 3 → ℝ) {x : Fin 3 → ℝ}
      (hV : DifferentiableAt ℝ V x) (i j : Fin 3) :
      torusPartial j (fun y => V y i) x = patchDeformationMatrix (fderiv ℝ V x) i j := by
    rw [torusPartial, fderiv_apply hV i]
    rfl
  have hTrace (τ : ℝ) (x : Fin 3 → ℝ) :
      torusDiv (fun y => B (τ, y)) x =
      (patchDeformationMatrix (fderiv ℝ (fun y => B (τ, y)) x)).trace := by
    have hSlice : DifferentiableAt ℝ (fun y => B (τ, y)) x :=
      ((hB.differentiable (by decide)) (τ, x)).comp x
        (hasFDerivAt_prodMk_right τ x).differentiableAt
    simp only [torusDiv, Matrix.trace, Matrix.diag, hPartial _ hSlice]
  have hCurl (τ : ℝ) (x : Fin 3 → ℝ) :
      torusCurl (fun y => u τ y ⨯₃ B (τ, y)) x =
      cartesianCurl (patchDeformationMatrix (fderiv ℝ (fun y => u τ y ⨯₃ B (τ, y)) x)) := by
    have hSlice := (hFlux τ).differentiable (by decide) x
    simp only [torusCurl, cartesianCurl, hPartial _ hSlice]
  have hDiv (τ : ℝ) (x : Fin 3 → ℝ) :
      (patchDeformationMatrix (fderiv ℝ (fun y => B (τ, y)) x)).trace = 0 := by
    rw [← hTrace τ x, ideal_mhd_divergence_preserved B
      (fun v y => u v y ⨯₃ B (v, y)) hB hFlux
      (fun v y => (hInd v y).trans (hCurl v y).symm) s₀ τ x, hTrace s₀ x]
    exact hInitial x
  exact ideal_mhd_flux_of_smooth_flow X u B hX hu (hB.differentiable (by decide))
    hFlow hDiv hInd S hS m s t

end Coelestis.Plasma
