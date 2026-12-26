import CoelestisStatements.Environmental.BandSaturationLogForcing

/-!
# The doubling increment of band absorption is always below its saturated value (EG-08)

Theory. Absorption by a band whose coefficient falls off exponentially from the line centre,
`k(ν) = k₀ exp (-|ν - ν₀|/ℓ)`. For large amounts the increment under doubling tends to
`2 ℓ log 2` (`bandAbsorption_doubling_tendsto`).

Assumptions. `k₀, ℓ, C > 0`.

Main result. For every finite `C` the increment is strictly smaller than `2 ℓ log 2`, and the
shortfall is at most `2 ℓ e^(-C k₀) log 2`. So "every doubling adds the same amount" is false at
each finite amount, not only in the optically thin limit, while the error decays exponentially.

Proof sketch. Subtracting two instances of `bandAbsorption_eq_integral`, the increment is
`2 ℓ ∫_a^{2a} (1 - e^(-u))/u du` with `a = C k₀`. The shortfall is `2 ℓ ∫_a^{2a} e^(-u)/u du`, a
positive integral bounded by `e^(-a) ∫_a^{2a} du/u`.

Not covered: other line shapes, overlap of bands, the conversion to radiative forcing.

Catalogue id: EG-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

open MeasureTheory Set

/-- The doubling increment is the saturated value minus an explicit positive integral. -/
theorem bandAbsorption_doubling_eq (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ) (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C =
      2 * ℓ * (Real.log 2 - ∫ u in (C * k₀)..(2 * (C * k₀)), Real.exp (-u) / u) := by
  sorry

/-- **No finite amount is fully saturated.** The doubling increment is strictly below
`2 ℓ log 2`, with an exponentially small shortfall. -/
theorem bandAbsorption_doubling_shortfall (k₀ ℓ ν₀ C : ℝ) (hk₀ : 0 < k₀) (hℓ : 0 < ℓ)
    (hC : 0 < C) :
    bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C < 2 * ℓ * Real.log 2 ∧
      2 * ℓ * Real.log 2 - (bandAbsorption k₀ ℓ ν₀ (2 * C) - bandAbsorption k₀ ℓ ν₀ C) ≤
        2 * ℓ * (Real.exp (-(C * k₀)) * Real.log 2) := by
  sorry

end Coelestis.Environmental
