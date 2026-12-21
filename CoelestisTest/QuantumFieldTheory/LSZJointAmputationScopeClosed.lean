import Coelestis.QuantumFieldTheory.LSZJointAmputationScopeClosed

/-! Known-answer check for QF-205. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open MeasureTheory Filter Set
open scoped Topology BigOperators

example (μ : Fin 1 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)] :
    Tendsto (fun ε : ℝ => ∏ i : Fin 1, (ε : ℂ) * Complex.I *
      scalarSpectralResolvent (μ i) ((ε : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 ((μ 0).real {0} : ℂ)) := by
  simpa using lsz_joint_scalar_amputation_scope_closed μ (fun _ => 0) (𝓝[>] 0)
    (fun _ => id) (fun _ => 1) 1 (fun _ => tendsto_id) tendsto_const_nhds

end Coelestis.QuantumFieldTheory
