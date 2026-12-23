import Coelestis.Microstructure.AllenCahnSphericalBarrier

set_option autoImplicit false

open Coelestis.Microstructure

example : |(2 : ℝ) / 2 - 2 / 1| ≤ 2 * 1 / (2 * (2 - 1)) :=
  allenCahn_sphere_distance_error 2 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-saturated case: `m = 3`, `R = 5`, `δ = 1`, `ρ = 6`. The theorem bounds the curvature error
`|3/5 − 3/6|` by `3·1/(5·4) = 3/20`. -/
example : |(3 : ℝ) / 5 - 3 / 6| ≤ 3 * 1 / (5 * (5 - 1)) :=
  allenCahn_sphere_distance_error 3 5 1 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [abs_of_pos])

/-- The upper and lower barrier residuals at `ε = 1/2`, `s = 1`, with the same geometry and the
minimal admissible speed `3/20`. -/
example :
    0 ≤ deriv (allenCahnWave (1 / 2)) 1 * (3 / 5 + 3 / 20) -
      (deriv (deriv (allenCahnWave (1 / 2))) 1 * 1 + deriv (allenCahnWave (1 / 2)) 1 * (3 / 6)) +
      (allenCahnWave (1 / 2) 1 ^ 3 - allenCahnWave (1 / 2) 1) / (1 / 2) ^ 2 ∧
    deriv (allenCahnWave (1 / 2)) 1 * (3 / 5 - 3 / 20) -
      (deriv (deriv (allenCahnWave (1 / 2))) 1 * 1 + deriv (allenCahnWave (1 / 2)) 1 * (3 / 6)) +
      (allenCahnWave (1 / 2) 1 ^ 3 - allenCahnWave (1 / 2) 1) / (1 / 2) ^ 2 ≤ 0 :=
  ⟨allenCahn_sphere_upper_residual (1 / 2) 1 3 5 1 6 (3 / 20) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num),
    allenCahn_sphere_lower_residual (1 / 2) 1 3 5 1 6 (3 / 20) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) (by norm_num)⟩
