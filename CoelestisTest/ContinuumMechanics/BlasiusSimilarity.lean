import Coelestis.ContinuumMechanics.BlasiusSimilarity

/-!
# FL-23 tests

The profile `f(η)=η` produces uniform streamwise velocity and zero transverse
velocity. At a point with `x=U=ν=1`, the local scale assumptions are realized
by the tangent line to the square-root thickness profile.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics.Test

private noncomputable def testScale (x : ℝ) : ℝ := (x + 1) / 2

example (y : ℝ) :
    blasiusSimilarityU 1 testScale (fun _ => 1) 1 y = 1 ∧
      blasiusSimilarityV 1 testScale id (fun _ => 1) 1 y = 0 := by
  simp [blasiusSimilarityU, blasiusSimilarityV]

example :
    deriv (fun a => blasiusSimilarityU 1 testScale (fun _ => 1) a 1) 1 +
      deriv (blasiusSimilarityV 1 testScale id (fun _ => 1) 1) 1 = 0 := by
  have hscale : HasDerivAt testScale (testScale 1 / (2 * 1)) 1 := by
    unfold testScale
    have hcoeff : ((1 : ℝ) + 1) / 2 / (2 * 1) = 1 / 2 := by norm_num
    rw [hcoeff]
    exact ((hasDerivAt_id (1 : ℝ)).add_const 1).div_const 2
  have h := blasius_similarity_reduction 1 1 1 1 testScale id
    (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [testScale])
    (by norm_num [testScale]) hscale
    hasDerivAt_id (fun η => hasDerivAt_const η 1) (fun η => hasDerivAt_const η 0)
  exact h.1

end Coelestis.ContinuumMechanics.Test
