import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MK-45 · Jackson–Hunt eutectic spacing: minimum-undercooling selection

In directional solidification of a binary eutectic with lamellar spacing `λ` at growth velocity
`V`, the Jackson–Hunt analysis gives the interface undercooling as the sum of a solutal term,
proportional to `V λ` (lateral diffusion between the lamellae), and a capillary term,
proportional to `1/λ` (curvature of the interfaces):

  `ΔT(λ) = K₁ V λ + K₂ / λ`,

with material constants `K₁, K₂ > 0`. Under the extremum (minimum-undercooling) hypothesis the
operating spacing is the minimizer of `ΔT`. This file proves that `ΔT` has exactly one minimizer
on `λ > 0`, characterised by `λ² V = K₂ / K₁` (equivalently, the stationarity condition
`dΔT/dλ = 0`), so `λ = √(K₂ / (K₁ V))`, and that the minimum undercooling is
`ΔT_min = 2 √(K₁ K₂ V)`; hence `ΔT_min² / V = 4 K₁ K₂` and `ΔT_min λ = 2 K₂`.

**Results.**
* `deriv_eutecticUndercooling_eq_zero_iff`: for `λ > 0`, `dΔT/dλ = 0 ⟺ λ² V = K₂ / K₁`.
* `eutecticUndercooling_isMin_iff`: for `λ > 0`, `λ` minimizes `ΔT` over `λ > 0` iff
  `λ² V = K₂ / K₁`.
* `eutecticSpacing_isMin`: `√(K₂ / (K₁ V))` is positive and minimizes `ΔT`.
* `existsUnique_eutecticSpacing`: exactly one positive spacing minimizes `ΔT`.
* `eutecticUndercooling_minSpacing`: `ΔT(√(K₂ / (K₁ V))) = 2 √(K₁ K₂ V)`.

**Version.** The two-term undercooling law is taken as given, with constant positive `K₁`, `K₂`
and growth velocity `V > 0`; the minimum-undercooling (extremum) criterion is the selection rule.

**Not covered:** the derivation of `K₁` and `K₂` from the Fourier-series solution of the
diffusion field ahead of the front and from the Gibbs–Thomson relation (lamellar or rod geometry,
volume fractions, contact angles, liquidus slopes); off-eutectic compositions; the stability
range of spacings and the actual spacing selection beyond the extremum hypothesis; rapid
solidification corrections.

Proof sketch: `ΔT'(λ) = K₁ V − K₂ / λ²`, which vanishes iff `λ² V = K₂ / K₁`. By AM–GM,
`K₁ V λ + K₂ / λ ≥ 2 √(K₁ K₂ V)` with equality iff `K₁ V λ = K₂ / λ`, i.e. `λ² V = K₂ / K₁`.

Catalogue id: not yet assigned (direction 55, Microstructure). Statement drafted by
Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Jackson–Hunt undercooling `ΔT(λ) = K₁ V λ + K₂ / λ` at lamellar spacing `lam`. -/
noncomputable def eutecticUndercooling (K₁ K₂ V lam : ℝ) : ℝ :=
  K₁ * V * lam + K₂ / lam

/-- Minimum-undercooling spacing `λ_ext = √(K₂ / (K₁ V))`. -/
noncomputable def eutecticSpacing (K₁ K₂ V : ℝ) : ℝ :=
  Real.sqrt (K₂ / (K₁ * V))

/-- For positive spacing, the undercooling is stationary iff `λ² V = K₂ / K₁`. -/
theorem deriv_eutecticUndercooling_eq_zero_iff {K₁ K₂ V lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) (hLam : 0 < lam) :
    deriv (eutecticUndercooling K₁ K₂ V) lam = 0 ↔ lam ^ 2 * V = K₂ / K₁ := by
  sorry

/-- A positive spacing minimizes the undercooling over all positive spacings iff
`λ² V = K₂ / K₁`. -/
theorem eutecticUndercooling_isMin_iff {K₁ K₂ V lam : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) (hLam : 0 < lam) :
    (∀ mu : ℝ, 0 < mu → eutecticUndercooling K₁ K₂ V lam ≤ eutecticUndercooling K₁ K₂ V mu) ↔
      lam ^ 2 * V = K₂ / K₁ := by
  sorry

/-- The spacing `√(K₂ / (K₁ V))` is positive and minimizes the undercooling over all positive
spacings. -/
theorem eutecticSpacing_isMin {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hV : 0 < V) :
    0 < eutecticSpacing K₁ K₂ V ∧ ∀ mu : ℝ, 0 < mu →
      eutecticUndercooling K₁ K₂ V (eutecticSpacing K₁ K₂ V) ≤ eutecticUndercooling K₁ K₂ V mu := by
  sorry

/-- Exactly one positive spacing minimizes the Jackson–Hunt undercooling. -/
theorem existsUnique_eutecticSpacing {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hV : 0 < V) :
    ∃! lam : ℝ, 0 < lam ∧
      ∀ mu : ℝ, 0 < mu → eutecticUndercooling K₁ K₂ V lam ≤ eutecticUndercooling K₁ K₂ V mu := by
  sorry

/-- The minimum undercooling is `2 √(K₁ K₂ V)`. -/
theorem eutecticUndercooling_minSpacing {K₁ K₂ V : ℝ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hV : 0 < V) :
    eutecticUndercooling K₁ K₂ V (eutecticSpacing K₁ K₂ V) = 2 * Real.sqrt (K₁ * K₂ * V) := by
  sorry

end Coelestis.Microstructure
