import Coelestis.Elasticity.SaintVenantOpenConvexAssembly
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# EA-61 · A nonaffine displacement on an open ball

The displacement with first component x₀² + x₀ and the other two
components zero produces a compatible strain on the unit ball. Its
center strain ε₀₀ is one, and reconstruction preserves this value.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.LinearElasticity Metric

local notation "V₃" => LeanSolid.Math.Vector 3

private def displacement (x : V₃) (i : Fin 3) : ℝ := if i = 0 then x 0 * x 0 + x 0 else 0

example : ∃ u : V₃ → V₃, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) (ball 0 1)) ∧
    strainField u 0 0 0 = 1 := by
  let ε (i j : Fin 3) (x : V₃) := strainField displacement x i j
  have hu (i : Fin 3) : ContDiffOn ℝ 3 (fun x => displacement x i) (ball 0 1) := by
    by_cases h : i = 0
    · simp only [displacement, ite_eq_left h]
      exact (show ContDiff ℝ 3 (fun x : V₃ => x 0 * x 0 + x 0) by fun_prop).contDiffOn
    · simp only [displacement, ite_eq_right h]
      exact contDiffOn_const
  have hPartial (i j : Fin 3) : ContDiffOn ℝ 2 (partialDeriv (fun x => displacement x i) j)
      (ball 0 1) := ((hu i).fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply contDiffOn_const
  have hε (i j : Fin 3) : ContDiffOn ℝ 2 (ε i j) (ball 0 1) := by
    have hHalf : ContDiffOn ℝ 2 (fun _ : V₃ => (1 / 2 : ℝ)) (ball 0 1) := contDiffOn_const
    simpa only [ε, strainField_apply] using hHalf.mul ((hPartial i j).add (hPartial j i))
  have hSymm (x : V₃) (_ : x ∈ ball 0 1) (i j : Fin 3) : ε i j x = ε j i x := by
    simp only [ε, strainField_apply, add_comm]
  have hCurl := saintVenant_incompatibility_of_displacement_on_open_3d isOpen_ball displacement hu
  obtain ⟨u, huNew, hRep, _⟩ := (saintVenant_doubleCurl_iff_displacement_mod_rigid_motion_3d
    (convex_ball (0 : V₃) 1) isOpen_ball ε hε hSymm).mp hCurl
  have hPartialOrigin : partialDeriv (fun x : V₃ => displacement x 0) 0 0 = 1 := by
    have hCoord : Differentiable ℝ (fun x : V₃ => x 0) := by fun_prop
    have hMul : Differentiable ℝ (fun x : V₃ => x 0 * x 0) := hCoord.mul hCoord
    change partialDeriv (fun x : V₃ => x 0 * x 0 + x 0) 0 0 = 1
    rw [partial_add hMul hCoord, partial_mul hCoord hCoord]
    norm_num [partial_coord, Pi.single_apply]
  refine ⟨u, huNew, ?_⟩
  rw [hRep 0 (mem_ball_self one_pos) 0 0]
  norm_num [ε, strainField_apply, hPartialOrigin]

end Coelestis.Elasticity
