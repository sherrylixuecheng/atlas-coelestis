import CoelestisStatements.CriticalPhenomena.YangMagnetizationAsymptotics

/-! CP-06 · Exact closed-form values at criticality and at a known ordered coupling. -/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Filter
open scoped Topology

example : yangOrderedMagnetization criticalCoupling = 0 := by
  rw [yangOrderedMagnetization, sinh_two_mul_criticalCoupling]
  norm_num [Real.zero_rpow]

example : yangOrderedMagnetization (Real.arsinh 2 / 2) =
    (15 / 16 : ℝ) ^ (1 / 8 : ℝ) := by
  rw [yangOrderedMagnetization,
    show 2 * (Real.arsinh 2 / 2) = Real.arsinh 2 by ring, Real.sinh_arsinh]
  norm_num

-- The physical deficit is eventually smaller than three times the first exponential scale.
example : ∀ᶠ K : ℝ in atTop, Real.exp (8 * K) * (1 - yangOrderedMagnetization K) < 3 :=
  yang_magnetization_low_temperature.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3))

end Coelestis.CriticalPhenomena
