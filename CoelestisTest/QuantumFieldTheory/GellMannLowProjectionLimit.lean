import Coelestis.QuantumFieldTheory.GellMannLowProjectionLimit

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example :
    Tendsto (fun _ : ℕ => ((2 : ℂ)⁻¹ • (2 : ℂ))) atTop (𝓝 1) := by
  have h := gellMannLow_projected_normalization atTop (ContinuousLinearMap.id ℂ ℂ)
    (fun _ : ℕ => (1 : ℂ)) (fun _ => 2) 1 tendsto_const_nhds
    (by simp) (by simp)
  simpa [smul_eq_mul] using h

end Coelestis.QuantumFieldTheory
