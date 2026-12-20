import Coelestis.Thermodynamics.CoolingWorkLadder
set_option autoImplicit false
namespace Coelestis.Thermodynamics
variable {X : Type*}
/-- Human reference: work--temperature tradeoffs under finite resources follow
the resource-theoretic formulation of Masanes and Oppenheim, Nat. Commun. 6
(2015), 6381, https://doi.org/10.1038/ncomms7381. -/
theorem cooling_parent_combined_bound (β Δ W J T : ℝ) (h₁ h₂ : ℝ)
    (hA : Δ / T ≤ h₁) (hB : Δ / T ≤ h₂) : Δ / T ≤ min h₁ h₂ :=
  cooling_ladder_temperature_combined (N := 0) β Δ W J T h₁ h₂ hA hB
end Coelestis.Thermodynamics
