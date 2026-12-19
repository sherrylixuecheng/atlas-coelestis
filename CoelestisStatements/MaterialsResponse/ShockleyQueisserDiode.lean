import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Detailed-balance diode power (MR-15)

In the ideal nondegenerate radiative diode model, positive photogeneration
and positive dark saturation current give the reduced diode current
G−D(exp(v)−1), where v is voltage in thermal units. The open-circuit voltage
and differential condition for an interior maximum-power point follow.
Spectral black-body integration and numerical efficiency optimization are
outside this reduced-model result.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Open circuit and the ideal radiative maximum-power stationarity equation. -/
theorem radiative_diode_voltage_relations (generation dark v : ℝ)
    (hDark : 0 < dark) (hGeneration : 0 < generation) :
    let current := fun x : ℝ => generation - dark * (Real.exp x - 1)
    (current v = 0 ↔ v = Real.log (1 + generation / dark)) ∧
    (deriv (fun x => x * current x) v = 0 ↔
      (1 + v) * Real.exp v = 1 + generation / dark) := by
  sorry

/-- The radiative diode has a unique global power maximizer on nonnegative
voltages, strictly below open circuit. -/
theorem radiative_diode_optimum (G D : ℝ) (hG : 0 < G) (hD : 0 < D) :
    let power := fun x : ℝ => x * (G - D * (Real.exp x - 1))
    ∃ v : ℝ, 0 < v ∧ v < Real.log (1 + G / D) ∧
      (1 + v) * Real.exp v = 1 + G / D ∧ power v = D * Real.exp v * v^2 ∧
      ∀ x : ℝ, 0 ≤ x → x ≠ v → power x < power v := by
  sorry

end Coelestis.MaterialsResponse
