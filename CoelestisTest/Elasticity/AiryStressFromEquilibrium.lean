import Coelestis.Elasticity.AiryStressFromEquilibrium
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# EA-57 · An affine equilibrium stress with nonzero shear

On the unit ball centered at (1,1), the diagonal stresses are x₀ and 2x₁,
and the symmetric shear is −x₁−2x₀. Both row divergences vanish by
cancellation. The reconstructed Airy stresses at the center are 1, 2, −3.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy Metric

local notation "V₂" => LeanSolid.Math.Vector 2

private def center : V₂ := fun _ => 1
private def stress (x : V₂) : Tensor 2 := !![x 0, -x 1 - 2 * x 0; -x 1 - 2 * x 0, 2 * x 1]

example : ∃ φ : V₂ → ℝ, ContDiffOn ℝ 3 φ (ball center 1) ∧
    normalStressX φ center = 1 ∧ normalStressY φ center = 2 ∧ shearStress φ center = -3 := by
  let D (i : Fin 2) : V₂ →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hCoord (i : Fin 2) : ContDiffOn ℝ 1 (fun x : V₂ => x i) (ball center 1) := by
    change ContDiffOn ℝ 1 (D i : V₂ → ℝ) (ball center 1)
    exact (D i).contDiff.contDiffOn
  have hConst : ContDiffOn ℝ 1 (fun _ : V₂ => (2 : ℝ)) (ball center 1) := contDiffOn_const
  have hSmooth (i j : Fin 2) : ContDiffOn ℝ 1 (fun x => stress x i j) (ball center 1) := by
    fin_cases i <;> fin_cases j
    · exact hCoord 0
    · exact (hCoord 1).neg.sub (hConst.mul (hCoord 0))
    · exact (hCoord 1).neg.sub (hConst.mul (hCoord 0))
    · exact hConst.mul (hCoord 1)
  have hSymm (x : V₂) (_ : x ∈ ball center 1) : stress x 0 1 = stress x 1 0 := rfl
  have hDiffX (x : V₂) : HasFDerivAt (fun y : V₂ => y 0) (D 0) x := (D 0).hasFDerivAt
  have hDiffY (x : V₂) : HasFDerivAt (fun y : V₂ => 2 * y 1) ((2 : ℝ) • D 1) x :=
    (D 1).hasFDerivAt.const_mul 2
  have hDiffXY (x : V₂) : HasFDerivAt (fun y : V₂ => -y 1 - 2 * y 0)
      (-(D 1) - (2 : ℝ) • D 0) x := (D 1).hasFDerivAt.neg.sub ((D 0).hasFDerivAt.const_mul 2)
  have hEquil (x : V₂) (_ : x ∈ ball center 1) (i : Fin 2) :
      partialDeriv (fun y => stress y i 0) 0 x + partialDeriv (fun y => stress y i 1) 1 x = 0 := by
    fin_cases i
    · change partialDeriv (fun y => y 0) 0 x + partialDeriv (fun y => -y 1 - 2 * y 0) 1 x = 0
      unfold partialDeriv
      rw [(hDiffX x).fderiv, (hDiffXY x).fderiv]
      norm_num [D, Pi.single_apply]
    · change partialDeriv (fun y => -y 1 - 2 * y 0) 0 x + partialDeriv (fun y => 2 * y 1) 1 x = 0
      unfold partialDeriv
      rw [(hDiffXY x).fderiv, (hDiffY x).fderiv]
      norm_num [D, Pi.single_apply]
  obtain ⟨φ, hSmoothφ, hRep⟩ := airy_stress_of_equilibrium_on_convex
    (convex_ball center 1) isOpen_ball stress hSmooth hSymm hEquil
  refine ⟨φ, hSmoothφ, ?_⟩
  have hAtCenter := hRep center (mem_ball_self one_pos)
  rcases hAtCenter with ⟨hXX, hYY, hXY⟩
  rw [hXX, hYY, hXY]
  norm_num [stress, center]

end Coelestis.Elasticity
