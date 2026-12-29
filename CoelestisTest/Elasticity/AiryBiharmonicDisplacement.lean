import Coelestis.Elasticity.AiryBiharmonicDisplacement
import LeanSolid.Math.Calculus.Theorems
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# EA-57 · Nonzero displacement shear from a biharmonic Airy potential

The mixed monomial x₀x₁ is biharmonic on the plane. With compliance a=1,
b=0, the reconstructed displacement has actual shear strain −1 at the
center of the open unit ball.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open LeanSolid.Math LeanSolid.Plane.Airy LeanSolid.LinearElasticity Metric

local notation "V₂" => LeanSolid.Math.Vector 2

private def xy (x : V₂) : ℝ := x 0 * x 1

example : ∃ u : V₂ → V₂, (∀ i, ContDiffOn ℝ 3 (fun x => u x i) (ball 0 1)) ∧
    strainField u 0 0 1 = -1 := by
  have hSmooth : ContDiff ℝ 4 xy := by unfold xy; fun_prop
  have hDx : partialDeriv xy 0 = fun x => x 1 := by
    unfold xy
    rw [partial_mul (by fun_prop) (by fun_prop)]
    funext x
    simp [partial_coord]
  have hDy : partialDeriv xy 1 = fun x => x 0 := by
    unfold xy
    rw [partial_mul (by fun_prop) (by fun_prop)]
    funext x
    simp [partial_coord]
  have hDConst (i j : Fin 2) : partialDeriv (fun x : V₂ => x i) j =
      fun _ => (Pi.single j (1 : ℝ) : V₂) i := funext fun x => partial_coord i j x
  have hLap (x : V₂) : airyBilaplacian xy x = 0 := by
    simp [airyBilaplacian, hDx, hDy, hDConst, partial_const]
  obtain ⟨u, hSmoothU, hRep⟩ := (airy_biharmonic_iff_compatible_displacement
    (convex_ball (0 : V₂) 1) isOpen_ball 1 0 one_ne_zero xy hSmooth.contDiffOn).mp
      (fun x _ => hLap x)
  refine ⟨u, hSmoothU, ?_⟩
  rw [(hRep 0 (mem_ball_self one_pos)).2.2]
  norm_num [strainXY, shearStress, hDx, partial_coord, Pi.single_apply]

end Coelestis.Elasticity
