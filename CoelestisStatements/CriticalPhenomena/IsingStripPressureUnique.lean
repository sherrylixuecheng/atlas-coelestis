import CoelestisStatements.CriticalPhenomena.IsingStripPressure

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_strip_pressure_unique (w : ℕ) (K : ℝ) (p q : ℝ)
    (hp : Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
      ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 p))
    (hq : Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
      ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 q)) :
    p = q := by sorry

end Coelestis.CriticalPhenomena
