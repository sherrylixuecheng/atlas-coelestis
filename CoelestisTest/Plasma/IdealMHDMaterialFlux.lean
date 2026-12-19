import Coelestis.Plasma.IdealMHDMaterialFlux

/-! A stationary flow and uniform magnetic field satisfy the flux theorem
for every smooth parametrization. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma Coelestis.ContinuumMechanics MeasureTheory
open scoped Matrix

example (B₀ : Fin 3 → ℝ) (S : ℝ × ℝ → Fin 3 → ℝ) (hS : Differentiable ℝ S)
    (m : Measure (ℝ × ℝ)) (s t : ℝ) :
    (∫ z, (materialFluxFrame B₀ (fderiv ℝ S z (1, 0)) (fderiv ℝ S z (0, 1))).det ∂m) =
      ∫ z, (materialFluxFrame B₀ (fderiv ℝ S z (1, 0)) (fderiv ℝ S z (0, 1))).det ∂m := by
  refine ideal_mhd_flux_of_smooth_flow Prod.snd (fun _ _ => 0) (fun _ => B₀)
    contDiff_snd (fun _ => differentiable_const _) (differentiable_const _) ?_ ?_ ?_ S hS m s t
  · intro τ a
    rw [fderiv_snd] <;> rfl
  · intro τ x
    simp [patchDeformationMatrix, Matrix.trace]
  · intro τ x
    simp [patchDeformationMatrix, cartesianCurl]
    funext i
    fin_cases i <;> rfl

example (B₀ : Fin 3 → ℝ) :
    (materialFluxFrame B₀ (Pi.single 0 1) (Pi.single 1 1)).det = B₀ 2 := by
  simp [Matrix.det_fin_three, materialFluxFrame, Pi.single_apply]

end CoelestisTest.Plasma
