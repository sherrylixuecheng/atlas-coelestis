import CoelestisStatements.Astrophysics.BondiSonicSlope
import CoelestisStatements.Astrophysics.BondiPolytropicGlobalBranch

/-!
# AC-16 · Polytropic sonic crossing

Work with positive normalized radius and Mach number, 1 < γ < 5/3.
Both critical Bernoulli potentials have equal value and zero derivative
at one. Their curvatures need not agree. Monotonicity traps the selected
root near one, and the ratio of quadratic increments determines the
transonic derivative. This concerns the first derivative at the sonic
point, not higher regularity or time-dependent stability.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.Astrophysics

theorem bondi_selected_sonic_slope (F H u v M : ℝ → ℝ)
    (hF : ∀ y : ℝ, 0 < y → HasDerivAt F ((y-1)*u y) y)
    (hH : ∀ y : ℝ, 0 < y → HasDerivAt H ((y-1)*v y) y)
    (hu : ContinuousAt u 1) (hv : ContinuousAt v 1)
    (hpos : ∀ y, 0 < y → 0 < u y)
    (hM : ∀ x : ℝ, 0 < x → 0 < M x ∧ F (M x) = H x ∧
      (x < 1 → 1 < M x) ∧ (1 < x → M x < 1) ∧ (x = 1 → M x = 1)) :
    HasDerivAt M (-Real.sqrt (v 1 / u 1)) 1 := by
  sorry

/-- The squared magnitude is (5−3γ)/2 in sonic units. -/
theorem bondi_polytropic_sonic_derivative (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (M : ℝ → ℝ) (hM : ∀ x : ℝ, 0 < x → IsBondiPolytropicMach γ x (M x)) :
    HasDerivAt M (-Real.sqrt ((5 - 3*γ)/2)) 1 := by
  sorry

end Coelestis.Astrophysics
