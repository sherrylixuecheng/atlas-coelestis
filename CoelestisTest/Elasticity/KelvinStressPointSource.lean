import Coelestis.Elasticity.KelvinStressPointSource
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# EA-21 · Nonzero Kelvin stress work for a test through the origin

A compactly supported smooth bump of height one at the pole gives total
row work +1 for μ = 1, λ = ν = 0 and unit force components.
-/

set_option autoImplicit false
open MeasureTheory Metric

namespace Coelestis.Elasticity

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

private noncomputable def sourceBump : ContDiffBump (0 : E₃) :=
  ⟨1, 2, by norm_num, by norm_num⟩

example : (∫ x : E₃, ∑ j, kelvinFrechetStress 1 0 0 (fun _ => 1) x 0 j *
    fderiv ℝ sourceBump x (EuclideanSpace.single j 1)) = 1 := by
  have hzero : sourceBump 0 = 1 := sourceBump.one_of_mem_closedBall (by simp [sourceBump])
  have h := (kelvin_frechet_stress_point_source 1 0 0 (fun _ => 1)
    one_pos (by norm_num) (by norm_num) sourceBump sourceBump.contDiff
    sourceBump.hasCompactSupport 0).2
  simpa only [one_mul, hzero] using h

end Coelestis.Elasticity
