import Coelestis.Elasticity.PrandtlWarpingReconstruction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# EA-19 · A nonzero Prandtl shear recovered from warping

For μ=α=1, the supplied Prandtl function `−x₀²` on a unit ball meets the
Poisson and axial hypotheses. At the center (1,0,0), the reconstructed
native shear stresses are `(0,2)` and the strong residual vanishes.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion ContinuumMechanics.NavierLame Metric

local notation "V₃" => Fin 3 → ℝ

private def sectionPoint : V₃ := ![1, 0, 0]
private def prandtlSample (x : V₃) : ℝ := -(x 0 ^ 2)

example : ∃ ψ : V₃ → ℝ, ContDiffOn ℝ 3 ψ (ball sectionPoint 1) ∧
    2 * strain (disp 1 ψ) 0 2 sectionPoint = 0 ∧
    2 * strain (disp 1 ψ) 1 2 sectionPoint = 2 ∧
    ∀ i, res 3 1 (disp 1 ψ) i sectionPoint = 0 := by
  have hC : ContDiff ℝ 3 prandtlSample := by unfold prandtlSample; fun_prop
  have hCoord : Differentiable ℝ (fun x : V₃ => x 0) := by fun_prop
  have h0 : pd prandtlSample 0 = fun x => -2 * x 0 := by
    unfold prandtlSample
    rw [pd_neg', pd_sq hCoord, pd_coord]
    funext x
    norm_num
  have hOther (j : Fin 3) (hj : j ≠ 0) : pd prandtlSample j = fun _ => 0 := by
    unfold prandtlSample
    rw [pd_neg', pd_sq hCoord, pd_coord]
    funext x
    simp [hj]
  have hAxial (x : V₃) (_ : x ∈ ball sectionPoint 1) : pd prandtlSample 2 x = 0 := by
    rw [hOther 2 (by decide)]
  have hPoisson (x : V₃) (_ : x ∈ ball sectionPoint 1) : planeLap prandtlSample x = -2 * 1 * 1 := by
    unfold planeLap
    rw [h0, hOther 1 (by decide), pd_const, pd_mul (differentiable_const _) hCoord, pd_const, pd_coord]
    norm_num
  obtain ⟨ψ, hψ, hRep⟩ := prandtl_reconstructs_torsion_warping (convex_ball sectionPoint 1)
    isOpen_ball 1 1 one_ne_zero one_ne_zero prandtlSample hC.contDiffOn hAxial hPoisson
  obtain ⟨_, _, h₁, h₂, hRes⟩ := hRep sectionPoint (mem_ball_self one_pos)
  refine ⟨ψ, hψ, ?_, ?_, hRes 3⟩
  · rw [hOther 1 (by decide)] at h₁
    simpa using h₁
  · rw [h0] at h₂
    norm_num [sectionPoint] at h₂
    simpa [sectionPoint] using congrArg (fun s : ℝ => 2 * s) h₂

end Coelestis.Elasticity
