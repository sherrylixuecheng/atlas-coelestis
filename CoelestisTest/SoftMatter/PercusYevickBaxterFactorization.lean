import Coelestis.SoftMatter.PercusYevickBaxterFactorization

/-! Tests for PS-21's Baxter factorization. At `η = 1/2` the moment equations hold with `a = 8`,
`b = -3` (`Q(r) = 4r² - 3r - 1`), so the factorization applies at a nonzero density. -/

set_option autoImplicit false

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

/-! Non-vacuity: every hypothesis holds at `η = 1/2`, `k = π`. -/
example : ((1 - 6 * (1 / 2 : ℝ) / Real.pi * percusYevickDirectTransform (1 / 2) Real.pi : ℝ) : ℂ) =
    percusYevickBaxterTransform (1 / 2) 8 (-3) Real.pi *
      percusYevickBaxterTransform (1 / 2) 8 (-3) (-Real.pi) :=
  percusYevick_baxter_factorization (1 / 2) 8 (-3) Real.pi (by norm_num) Real.pi_ne_zero
    (by rw [half_moment0]; norm_num) (by rw [half_moment1]; norm_num)

/-! Known answer: at zero density the Baxter factor transform is `1`. -/
example (a b k : ℝ) : percusYevickBaxterTransform 0 a b k = 1 := by
  simp [percusYevickBaxterTransform]

/-! Known answer: the cosine moment of `Q(r) = 4r² - 3r - 1` at `k = π` is `-2/π²`. -/
example : (∫ r in (0 : ℝ)..1, Real.cos (Real.pi * r) * percusYevickBaxterFactor 8 (-3) r) =
    -2 / Real.pi ^ 2 := by
  rw [percusYevick_baxter_cos_integral 8 (-3) Real.pi Real.pi_ne_zero, Real.cos_pi, Real.sin_pi]
  ring

end CoelestisTest.SoftMatter
