import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic

/-!
# Two-sided bound for the exact Schwarzschild light deflection integral (GR-03)

GR-46 differentiates the zero of a truncated orbit. Here the full deflection integral is bounded.
Let `r₀` be the closest approach and `ε = GM/(c² r₀)`. The first integral of the null orbit is
`(du/dφ)² = (1 - 2ε) u₀² - u² + 2 M u³`. With `u = u₀ sin χ` it factors as
`u₀² cos² χ (1 - 2 ε g(χ))`, `g = sin χ + 1/(1 + sin χ)`, so the total deflection is
`α(ε) = 2 ∫₀^{π/2} ((1 - 2 ε g)^{-1/2} - 1) dχ`. For `0 ≤ ε ≤ 1/6`,
`4 ε ≤ α(ε) ≤ 4 ε + 18 ε²`.

Setting: the integral is the definition; the reduction from the geodesic is explained above and is
not formalized. Proof sketch: `1 ≤ g ≤ 3/2`, `∫ g = 2`, and
`1 + y ≤ (1 - 2y)^{-1/2} ≤ 1 + y + 3y²` for `0 ≤ y ≤ 1/4`.
Catalogue id: GR-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Real Set

open scoped Interval

namespace Coelestis.GeneralRelativity

/-- The angular factor `g(χ) = sin χ + 1/(1 + sin χ)` of the null orbit integral. -/
noncomputable def deflectionProfile (χ : ℝ) : ℝ := sin χ + 1 / (1 + sin χ)

/-- Total deflection of a null Schwarzschild orbit with `ε = GM/(c² r₀)`. -/
noncomputable def schwarzschildDeflection (ε : ℝ) : ℝ :=
  2 * ∫ χ in (0 : ℝ)..π / 2, (1 / √(1 - 2 * (ε * deflectionProfile χ)) - 1)

/-- The profile integrates to two, which gives Einstein's coefficient four. -/
theorem integral_deflectionProfile : ∫ χ in (0 : ℝ)..π / 2, deflectionProfile χ = 2 := by
  sorry

/-- Einstein's value `4 ε` with an explicit second-order error for the exact deflection. -/
theorem schwarzschildDeflection_bounds {ε : ℝ} (hWeak : ε ∈ Icc (0 : ℝ) (1 / 6)) :
    4 * ε ≤ schwarzschildDeflection ε ∧ schwarzschildDeflection ε ≤ 4 * ε + 18 * ε ^ 2 := by
  sorry

end Coelestis.GeneralRelativity
