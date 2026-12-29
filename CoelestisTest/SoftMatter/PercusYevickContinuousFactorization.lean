import Coelestis.SoftMatter.PercusYevickContinuousFactorization

/-! At packing fraction one half the physical core moment is nonzero,
and the nonzero-density Baxter moment equations yield the limit 1/64. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private lemma half_moment0 :
    (∫ r in (0 : ℝ)..1, percusYevickBaxterFactor 8 (-3) r) = -7 / 6 := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => 4 * x ^ 3 / 3 - 3 * x ^ 2 / 2 - x)
      (percusYevickBaxterFactor 8 (-3) r) r := by
    have h := hasDerivAt_id r
    exact ((((h.pow 3).const_mul 4).div_const 3).sub (((h.pow 2).const_mul 3).div_const 2)).sub h
      |>.congr_deriv (by simp [percusYevickBaxterFactor]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by unfold percusYevickBaxterFactor; fun_prop) _ _)]
  norm_num

private lemma half_moment1 :
    (∫ r in (0 : ℝ)..1, r * percusYevickBaxterFactor 8 (-3) r) = -1 / 2 := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ 4 - x ^ 3 - x ^ 2 / 2)
      (r * percusYevickBaxterFactor 8 (-3) r) r := by
    have h := hasDerivAt_id r
    exact (((h.pow 4).sub (h.pow 3)).sub ((h.pow 2).div_const 2))
      |>.congr_deriv (by simp [percusYevickBaxterFactor]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by unfold percusYevickBaxterFactor; fun_prop) _ _)]
  norm_num

example :
    Tendsto (fun k : ℝ =>
      (percusYevickBaxterTransform (1 / 2) 8 (-3) k *
        percusYevickBaxterTransform (1 / 2) 8 (-3) (-k))⁻¹)
      (𝓝 0) (𝓝 (1 / 64 : ℂ)) := by
  have h := percusYevick_baxter_structure_factor_limit (1 / 2) 8 (-3) (by norm_num)
    (by norm_num) (by rw [half_moment0]; norm_num) (by rw [half_moment1]; norm_num)
  norm_num at h ⊢
  exact h

example : percusYevickContinuousDirectTransform (1 / 2) 0 = -21 * Real.pi := by
  rw [(percusYevick_continuous_direct_transform (1 / 2)).2.2]
  have h := percusYevick_inverse_compressibility (1 / 2) (by norm_num)
  norm_num at h
  linear_combination -(Real.pi / 3) * h

end CoelestisTest.SoftMatter
