import CoelestisStatements.CriticalPhenomena.IsingWidthTwoSpectrum

/-!
# CP-05 · Width-two Kaufman pressure assembly at zero coupling

This records the zero-coupling specialization of the finite-width Kaufman strip
pressure.  The explicit rate is `4`, so the normalized height pressure is
`log 4 / 2`.  It is a finite-width check of the transfer-spectrum route, not an
infinite-width Onsager limit.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_width_two_zero_coupling_pressure :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h 0) /
      ((h : ℝ) + 1) / 2) atTop (𝓝 (Real.log 4 / 2)) := by
  sorry

end Coelestis.CriticalPhenomena
