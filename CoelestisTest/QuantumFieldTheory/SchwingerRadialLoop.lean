import Coelestis.QuantumFieldTheory.SchwingerRadialLoop

/-! QF-129 tests. The denominator shift is positive, the cutoff is finite and
nonnegative, and the stated Fourier/angular normalization has the expected
limit. These checks stay at the prescribed radial-integral level. -/

set_option autoImplicit false
open Filter Topology

namespace Coelestis.QuantumFieldTheory

example : schwingerRadialLoop 1 1 = 1 / 8 := by
  rw [schwinger_radial_loop_cutoff (D := 1) (cutoff := 1) (by norm_num) (by norm_num)]
  norm_num

example : schwingerRadialLoop 2 0 = 0 := by
  rw [schwinger_radial_loop_cutoff (D := 2) (cutoff := 0) (by norm_num) (by norm_num)]
  norm_num

example : schwingerRadialLoop 2 2 = 1 / 16 := by
  rw [schwinger_radial_loop_cutoff (D := 2) (cutoff := 2) (by norm_num) (by norm_num)]
  norm_num

example : Tendsto (fun cutoff => schwingerRadialLoop 1 cutoff / (16 * Real.pi ^ 2))
    atTop (𝓝 (1 / (32 * Real.pi ^ 2))) := by
  simpa using schwinger_radial_loop_limit (D := 1) (by norm_num)

end Coelestis.QuantumFieldTheory
