import Coelestis.Microstructure.AllenCahnBarrierScopeClosed
namespace Coelestis.Microstructure
open Set
#check allenCahn_barrier_scope_closed
example : |(2 : ℝ) / 2 - 2 / 1| ≤ 2 * 1 / (2 * (2 - 1)) := by
  exact allenCahn_sphere_distance_error 2 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example (T : ℝ) (hT : 0 < T) : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc 0 1, (0 : ℝ) ≤ 0 := by norm_num
end Coelestis.Microstructure
example : 0 ≤ deriv (allenCahnWave 1) 0 * (0 / 2 + 0) -
    (deriv (deriv (allenCahnWave 1)) 0 * 1 + deriv (allenCahnWave 1) 0 * (0 / 2)) +
    (allenCahnWave 1 0 ^ 3 - allenCahnWave 1 0) / 1 ^ 2 := by
  exact allenCahn_sphere_upper_residual 1 0 0 2 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : deriv (allenCahnWave 1) 0 * (0 / 2 - 0) -
    (deriv (deriv (allenCahnWave 1)) 0 * 1 + deriv (allenCahnWave 1) 0 * (0 / 2)) +
    (allenCahnWave 1 0 ^ 3 - allenCahnWave 1 0) / 1 ^ 2 ≤ 0 := by
  exact allenCahn_sphere_lower_residual 1 0 0 2 1 2 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
