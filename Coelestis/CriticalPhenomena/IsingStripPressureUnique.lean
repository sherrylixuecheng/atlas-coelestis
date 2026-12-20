import Coelestis.CriticalPhenomena.IsingStripPressure

/-!
# CP-05 · Uniqueness of a fixed-width strip pressure

If the normalized periodic Ising partition logarithm has two real limits at a
fixed width and coupling, those limits coincide. This isolates the uniqueness
step used when assembling finite-width pressure constructions.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

theorem ising_strip_pressure_unique (w : ℕ) (K : ℝ) (p q : ℝ)
    (hp : Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
      ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 p))
    (hq : Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
      ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 q)) :
    p = q := by
  exact tendsto_nhds_unique hp hq

end Coelestis.CriticalPhenomena
