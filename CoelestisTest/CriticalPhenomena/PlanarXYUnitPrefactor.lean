import Coelestis.CriticalPhenomena.PlanarXYUnitPrefactor

/-!
# Checks for the planar XY off-diagonal gap and unit prefactor

At zero coupling a nearest-neighbor pair attains the gap bound in a free
box. At positive inverse temperature `β = 1/8`, the high-temperature
charge estimate gives a joint witness for a positive decay rate and
prefactor `2`, so the unit-prefactor theorem applies to the free limit.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example :
    planarXYCorrelation 1 0 (0, 0) (1, 0) = 1 - Real.exp (-8 * 0) := by
  rw [planarXY_zero_off_diagonal 1 (0, 0) (1, 0) (by decide) (by decide) (by decide)]
  norm_num

example :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation (1 / 8) x y ≤ Real.exp (-d * planarXYRadius x y) := by
  have hβ : 0 < (1 : ℝ) / 8 := by norm_num
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine planarXY_exponential_unit_prefactor hβ.le (A := 2) (by norm_num) hc fun x y => ?_
  have hCast : Real.exp (-(Real.log 2) * (planarXYRadius x y : ℝ)) =
      ((1 : ℝ) / 2) ^ planarXYRadius x y := by
    rw [mul_comm, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ)),
      one_div]
  have hFree := (le_abs_self _).trans (XYFourier.free_high_temperature_decay hβ.le x y)
  rw [hCast]
  norm_num at hFree
  exact hFree.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

end Coelestis.CriticalPhenomena
