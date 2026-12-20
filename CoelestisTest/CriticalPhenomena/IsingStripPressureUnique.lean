import CoelestisStatements.CriticalPhenomena.IsingStripPressureUnique
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

example (w : ℕ) (K p : ℝ)
    (hp : Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
      ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 p)) :
    p = p := by rfl

end Coelestis.CriticalPhenomena
