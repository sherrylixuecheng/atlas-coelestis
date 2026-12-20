import CoelestisStatements.MaterialsResponse.ShockleyQueisserGlobalMaximum

/-!
# MR-15 · Restricted infinite-spectrum detailed-balance assembly

This assembly combines global attainment for the full Planck-tail model with
pointwise removal of the finite upper spectral cutoff at a fixed positive gap.
It deliberately does not assert an optimality equation in the band gap or a
numerical maximizer.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem shockley_queisser_restricted_assembly (source cell gain emission incident g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hi : 0 < incident) (hgap : 0 < g) :
    (∃ g₀ v₀ : ℝ, 0 ≤ g₀ ∧ 0 < v₀ ∧
      (1 + v₀) * Real.exp v₀ =
        1 + gain * sqPhotonTail source g₀ / (emission * sqPhotonTail cell g₀) ∧
      0 < sqPower source cell gain emission g₀ v₀ / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g₀ v₀ / incident) ∧
    Tendsto (fun c => spectralWindowEfficiency source cell c gain emission incident (g, v)) atTop
      (𝓝 (v * (gain * (∫ e in Ioi g, planckPhotonSpectrum source e) -
        emission * (∫ e in Ioi g, planckPhotonSpectrum cell e) * (Real.exp v - 1)) / incident)) := by
  sorry

/-! Band-gap stationarity at an explicitly interior fixed-voltage critical point. -/

end Coelestis.MaterialsResponse
