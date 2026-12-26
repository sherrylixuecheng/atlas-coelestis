import CoelestisStatements.GeneralRelativity.CompleteNullCongruenceArea

import Mathlib.Tactic

/-!
# Area comparison for null generators regular on a finite affine interval (GR-48)

GR-48 needs regularity for every future affine parameter. If the expansion is regular on
`[0, Λ)` only, the focusing bound gives `θ(t) ≥ -m / (Λ - t)`, hence
`J(0) (Λ - t)^m ≤ J(t) Λ^m`. Letting `Λ → ∞` recovers monotone area. The ingoing cone of a round
sphere, `J = (1 - s)²`, attains equality and has decreasing area.

Setting: scalar Raychaudhuri inequality, transport law and nonnegative density are hypotheses.
The screen dimension is a positive natural number `m`.
Proof sketch: apply focusing from `t`; then `J / (Λ - s)^m` is nondecreasing.
Catalogue id: GR-48. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set MeasureTheory

namespace Coelestis.GeneralRelativity

/-- Lower bound for the expansion of a generator regular on `[0, Λ)`. -/
theorem null_expansion_ge_of_regular_before {θ θ' : ℝ → ℝ} {m Λ : ℝ} (hm : 0 < m)
    (hExpansion : ∀ s ∈ Ico 0 Λ, HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ∈ Ico 0 Λ, θ' s ≤ -(θ s ^ 2) / m)
    {t : ℝ} (ht : t ∈ Ico 0 Λ) : -(m / (Λ - t)) ≤ θ t := by
  sorry

/-- Area density bound on a generator regular on `[0, Λ)`. -/
theorem null_density_ge_of_regular_before {J θ θ' : ℝ → ℝ} {m : ℕ} {Λ : ℝ} (hm : 0 < m)
    (hExpansion : ∀ s ∈ Ico 0 Λ, HasDerivAt θ (θ' s) s)
    (hRaychaudhuri : ∀ s ∈ Ico 0 Λ, θ' s ≤ -(θ s ^ 2) / m)
    {t : ℝ} (ht : t ∈ Ico 0 Λ)
    (hDensity : ContinuousOn J (Icc 0 t))
    (hNonnegative : ∀ s ∈ Ioo 0 t, 0 ≤ J s)
    (hTransport : ∀ s ∈ Ioo 0 t, HasDerivAt J (θ s * J s) s) :
    J 0 * (Λ - t) ^ m ≤ J t * Λ ^ m := by
  sorry

/-- Areas of two cuts of a congruence whose generators are regular on `[0, Λ)`. -/
theorem null_cut_area_ge_of_regular_before
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (J θ θ' : X → ℝ → ℝ) {m : ℕ} {Λ t : ℝ} (hm : 0 < m) (ht : t ∈ Ico 0 Λ)
    (hExpansion : ∀ x, ∀ s ∈ Ico 0 Λ, HasDerivAt (θ x) (θ' x s) s)
    (hRaychaudhuri : ∀ x, ∀ s ∈ Ico 0 Λ, θ' x s ≤ -(θ x s ^ 2) / m)
    (hDensity : ∀ x, ContinuousOn (J x) (Icc 0 t))
    (hNonnegative : ∀ x, ∀ s ∈ Ioo 0 t, 0 ≤ J x s)
    (hTransport : ∀ x, ∀ s ∈ Ioo 0 t, HasDerivAt (J x) (θ x s * J x s) s)
    (hFirstArea : Integrable (fun x => J x 0) μ)
    (hLaterArea : Integrable (fun x => J x t) μ) :
    (∫ x, J x 0 ∂μ) * (Λ - t) ^ m ≤ (∫ x, J x t ∂μ) * Λ ^ m := by
  sorry

/-- The ingoing cone of the unit sphere: regular on `[0, 1)`, all local hypotheses hold with
`m = 2`, the density decreases, and the finite-interval bound is an equality. -/
theorem round_cone_density_decreases :
    (∀ s ∈ Ico (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -2 / (1 - x)) (-2 / (1 - s) ^ 2) s) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, -2 / (1 - s) ^ 2 ≤ -((-2 / (1 - s)) ^ 2) / 2) ∧
    (∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 / (1 - s) * (1 - s) ^ 2) s) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) ^ 2 < (1 - 0 : ℝ) ^ 2) ∧
    (∀ t : ℝ, (1 - 0 : ℝ) ^ 2 * (1 - t) ^ 2 = (1 - t) ^ 2 * 1 ^ 2) := by
  sorry

end Coelestis.GeneralRelativity
