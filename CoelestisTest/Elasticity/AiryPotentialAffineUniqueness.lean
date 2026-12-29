import Coelestis.Elasticity.AiryPotentialAffineUniqueness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# EA-57 · Nonzero shear is invariant under an affine shift

The Airy function x₀x₁ and its affine shift x₀x₁+2+3x₀−x₁ have the same
actual shear stress −1 at the center of the unit ball, where the shift is 2.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy Metric

local notation "V₂" => LeanSolid.Math.Vector 2

private def φ (x : V₂) : ℝ := x 0 * x 1
private def ψ (x : V₂) : ℝ := φ x + 2 + 3 * x 0 - x 1

example : shearStress φ (0 : V₂) = -1 ∧ shearStress ψ (0 : V₂) = -1 ∧ ψ 0 - φ 0 = 2 := by
  let D (i : Fin 2) : V₂ →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hCoord (i : Fin 2) : ContDiff ℝ 2 (fun x : V₂ => x i) := by
    change ContDiff ℝ 2 (D i : V₂ → ℝ)
    exact (D i).contDiff
  have hφ : ContDiff ℝ 2 φ := (hCoord 0).mul (hCoord 1)
  have hDouble : ContDiff ℝ 2 (fun _ : V₂ => (2 : ℝ)) := contDiff_const
  have hTriple : ContDiff ℝ 2 (fun _ : V₂ => (3 : ℝ)) := contDiff_const
  have hψ : ContDiff ℝ 2 ψ := ((hφ.add hDouble).add (hTriple.mul (hCoord 0))).sub (hCoord 1)
  let a : V₂ := fun i => if i = 0 then -3 else 1
  have hStress := (airy_equal_stress_iff_affine_difference_on_convex
    (convex_ball (0 : V₂) 1) isOpen_ball φ ψ hφ.contDiffOn hψ.contDiffOn).mpr
      ⟨-2, a, fun x _ => by simp [ψ, a]; ring⟩
  have hFirst : partialDeriv φ 0 = fun x => x 1 := by
    funext x
    have hDeriv : HasFDerivAt φ (x 0 • D 1 + x 1 • D 0) x :=
      (D 0).hasFDerivAt.mul (D 1).hasFDerivAt
    unfold partialDeriv
    rw [hDeriv.fderiv]
    norm_num [D, Pi.single_apply]
  have hShear : shearStress φ (0 : V₂) = -1 := by
    unfold shearStress
    rw [hFirst, partial_coord]
    norm_num [Pi.single_apply]
  refine ⟨hShear, ?_, by norm_num [ψ, φ]⟩
  exact (hStress 0 (mem_ball_self one_pos)).2.2.symm.trans hShear

end Coelestis.Elasticity
