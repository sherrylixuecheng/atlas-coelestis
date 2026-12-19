import Coelestis.AdvancedQuantum.ReverseCookL1Tail

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

example :
    Set.range (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry = (Set.univ : Set ℂ) := by
  refine reverseCook_complete_of_integrable_velocity
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry
    (fun _ => tendsto_const_nhds) (Set.subset_univ _) (D := Set.univ) (by simp) ?_
  intro y hy
  exact ⟨fun _ => 0, integrable_zero _ _ _, fun t _ => hasDerivAt_const t y⟩

end Coelestis.AdvancedQuantum
