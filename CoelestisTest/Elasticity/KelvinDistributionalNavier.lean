import Coelestis.Elasticity.KelvinDistributionalNavier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-21 · A unit point force in the distributional Navier equation

At μ = 1 and λ = ν = 0, choose a force with every component equal to one.
For the first displacement component, evaluation against a smooth compactly
supported bump of height one at the origin gives exactly −1.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped Space SchwartzMap

private noncomputable def poleBump : ContDiffBump (0 : Space 3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def poleTest : 𝓢(Space 3, ℝ) :=
  poleBump.hasCompactSupport.toSchwartzMap poleBump.contDiff

example :
    ∃ hBound : ∀ i, Space.IsDistBounded
      (fun x : Space 3 => kelvinDisplacement 1 0 (fun _ => 1) x.val i),
      ((Δᵈ (Space.distOfFunction _ (hBound 0))) +
        Space.distDeriv 0 (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hBound j))))
        poleTest = -1 := by
  obtain ⟨hBound, h⟩ := kelvin_distributional_navier 1 0 0 (fun _ => 1)
    one_pos (by norm_num) (by norm_num)
  refine ⟨hBound, ?_⟩
  have hη := congrArg (fun T : Physlib.Distribution ℝ (Space 3) ℝ => T poleTest) (h 0)
  have hpole : poleTest 0 = 1 :=
    poleBump.one_of_mem_closedBall (by simp [poleBump])
  simpa [smul_eq_mul, hpole] using hη

end Coelestis.Elasticity
