import CoelestisStatements.Plasma.IdealMHDDivergencePropagation
import CoelestisStatements.Plasma.IdealMHDMaterialFlux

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
  sorry

end Coelestis.Plasma
