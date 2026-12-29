import Coelestis.Elasticity.KelvinWeakGradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-21 · A nonzero Schwartz test for the weak Kelvin stress

For μ=1 and λ=ν=0, unit force components give −1 when the divergence of the
first actual stress row is paired with a compact smooth bump of height one.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open Physlib.Distribution
open scoped SchwartzMap

private noncomputable def poleBump : ContDiffBump (0 : Space 3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def poleTest : 𝓢(Space 3, ℝ) :=
  poleBump.hasCompactSupport.toSchwartzMap poleBump.contDiff

example :
    ∃ hS : ∀ i j, Space.IsDistBounded
      (fun x : Space 3 => kelvinFrechetStress 1 0 0 (fun _ => 1) (Space.basis.repr x) i j),
      (∑ j : Fin 3, Space.distDeriv j (Space.distOfFunction _ (hS 0 j))) poleTest = -1 := by
  obtain ⟨_, hS, _, h⟩ := kelvin_weak_stress_identification 1 0 0 (fun _ => 1)
    one_pos (by norm_num) (by norm_num)
  refine ⟨hS, ?_⟩
  have hη := congrArg (fun T : Physlib.Distribution ℝ (Space 3) ℝ => T poleTest) (h 0)
  have hpole : poleTest 0 = 1 := poleBump.one_of_mem_closedBall (by simp [poleBump])
  simpa [smul_eq_mul, hpole] using hη

end Coelestis.Elasticity
