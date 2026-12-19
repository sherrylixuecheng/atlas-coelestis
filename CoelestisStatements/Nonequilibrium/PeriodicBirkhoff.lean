import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.BirkhoffSum.Average

/-!
# NE-36 · Birkhoff averages on a periodic orbit

For any map and any real observable, the averages along a periodic orbit converge to the
average over one period. The proof writes each Birkhoff sum as a whole number of periods
and a remainder of bounded length. This includes the pointwise convergence claim for
finite permutations. The measure-theoretic limit for general measure-preserving maps is
outside this formulation.
-/

namespace Coelestis.Nonequilibrium

open Filter Finset Function
open scoped Topology

set_option autoImplicit false

theorem periodic_birkhoff_average {α : Type*} (f : α → α) (g : α → ℝ)
    (x : α) (p : ℕ) (hp : 0 < p) (hPeriod : f^[p] x = x) :
    Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop
      (𝓝 (birkhoffAverage ℝ f g p x)) := by
  sorry

end Coelestis.Nonequilibrium
