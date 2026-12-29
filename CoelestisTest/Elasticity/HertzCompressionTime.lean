import Coelestis.Elasticity.HertzCompressionTime

/-! The definite time integral is finite and at least one. The initial
dimensionless speed is one, fixing the reciprocal-velocity convention. -/

set_option autoImplicit false

open MeasureTheory Set

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity

example : hertzCompressionTimeKernel 0 = 1 := by
  simp [hertzCompressionTimeKernel, Real.zero_rpow (show (5 / 2 : ℝ) ≠ 0 by norm_num)]

example : 1 ≤ ∫ u in (0 : ℝ)..1, hertzCompressionTimeKernel u := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (continuous_const.intervalIntegrable 0 1 :
      IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1)
    hertz_compression_time_kernel_integrable (fun u hu => by
      have hSqrt : 0 < Real.sqrt (1 - u ^ (5 / 2 : ℝ)) :=
        Real.sqrt_pos.2 (sub_pos.2 (Real.rpow_lt_one hu.1.le hu.2 (by norm_num)))
      have hBound : Real.sqrt (1 - u ^ (5 / 2 : ℝ)) ≤ 1 := by
        calc
          Real.sqrt (1 - u ^ (5 / 2 : ℝ)) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (sub_le_self _ (Real.rpow_nonneg hu.1.le _))
          _ = 1 := Real.sqrt_one
      simpa only [hertzCompressionTimeKernel, inv_one] using
        (inv_le_inv₀ zero_lt_one hSqrt).2 hBound)
  simpa using h

end CoelestisTest.Elasticity
