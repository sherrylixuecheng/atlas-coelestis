import CoelestisStatements.CriticalPhenomena.IsingStripPressure
import CoelestisStatements.CriticalPhenomena.IsingPositiveEigenpair

/-!
# CP-05 · Existence of the strip-pressure function

For each fixed cyclic width the positive eigenpair gives a height limit
of the actual periodic spin partition function. At zero coupling its
eigenvalue is the number of row configurations. The positive-coupling
finite-width spectral evaluation and the joint thermodynamic limit
require further arguments.
-/

set_option autoImplicit false
open Filter Matrix
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_strip_pressure_exists (w : ℕ) (K : ℝ) :
    ∃ p : ℝ,
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
        ((w : ℝ) + 1)) atTop (𝓝 p) := by
  sorry

theorem ising_strip_pressure_zero_coupling (w : ℕ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h 0) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log 2)) := by
  sorry

end Coelestis.CriticalPhenomena
