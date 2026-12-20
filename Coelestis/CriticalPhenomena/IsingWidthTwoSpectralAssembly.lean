import Coelestis.CriticalPhenomena.IsingWidthTwoSpectrum

/-!
# CP-05 · Width-two Kaufman pressure assembly at zero coupling

The finite-width width-two pressure theorem specializes at zero coupling to the
explicit transfer rate `4`, giving normalized pressure `log 4 / 2`. Human route: Onsager
(1944) and Kaufman transfer-matrix decomposition, summarized at
https://arxiv.org/pdf/1103.3347.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_width_two_zero_coupling_pressure :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h 0) /
      ((h : ℝ) + 1) / 2) atTop (𝓝 (Real.log 4 / 2)) := by
  have hzero := ising_width_two_pressure 0
  have hrate : isingWidthTwoRate 0 = 4 := by
    have hs : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num [isingWidthTwoRate, hs]
  simpa [hrate] using hzero

end Coelestis.CriticalPhenomena
