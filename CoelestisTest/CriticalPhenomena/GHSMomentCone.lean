import Coelestis.CriticalPhenomena.GHSMomentCone

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

example (i : V) : 0 ≤ ∑ q : V → GHSCell, Real.exp (ghsT (q i)) :=
  ghs_sum_nonneg (ghs_exp (ghs_site i ghsT ⟨1,0,0,0,fun _ => by simp⟩))

end Coelestis.CriticalPhenomena
