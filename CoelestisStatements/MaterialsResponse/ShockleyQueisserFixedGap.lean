import CoelestisStatements.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import CoelestisStatements.MaterialsResponse.ShockleyQueisserGlobalMaximum

/-! MR-15 foundation: fixed-gap diode optimization and gap differentiability. -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem sq_fixed_gap_optimizer (source cell gain emission g : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hgap : 0 ≤ g) :
    ∃ v : ℝ, 0 < v ∧
      (1 + v) * Real.exp v =
        1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v ∧
      ∀ u : ℝ, 0 ≤ u → sqPower source cell gain emission g u ≤
        sqPower source cell gain emission g v := by
  sorry

theorem sq_stationary_voltage_unique (C u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huEq : (1 + u) * Real.exp u = C)
    (hvEq : (1 + v) * Real.exp v = C) : u = v := by
  sorry


end Coelestis.MaterialsResponse
