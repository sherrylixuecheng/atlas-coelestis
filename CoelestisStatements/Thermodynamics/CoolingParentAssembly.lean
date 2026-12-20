import CoelestisStatements.Thermodynamics.CoolingWorkLadder
import Mathlib
set_option autoImplicit false
namespace Coelestis.Thermodynamics
variable {X : Type*}
theorem cooling_parent_combined_bound (β Δ W J T : ℝ) (h₁ h₂ : ℝ)
    (hA : Δ / T ≤ h₁) (hB : Δ / T ≤ h₂) : Δ / T ≤ min h₁ h₂ := by
  exact cooling_ladder_temperature_combined (N := 0) β Δ W J T h₁ h₂ hA hB
end Coelestis.Thermodynamics
