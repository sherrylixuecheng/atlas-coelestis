import Coelestis.MaterialsResponse.ShockleyQueisserGlobalMaximum
import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import Coelestis.MaterialsResponse.ShockleyQueisserBandGapDerivative

/-! MR-15 restricted assembly of the unbounded-gap maximum and fixed-gap cutoff limit.

Human route: Shockley--Queisser detailed balance, J. Appl. Phys. 32 (1961),
https://pubs.aip.org/aip/jap/article/32/3/510/505950/Detailed-Balance-Limit-of-Efficiency-of-p-n.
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
  constructor
  · obtain ⟨g₀, v₀, hg₀, hv₀, hstat, hpower, hmax⟩ :=
      sq_global_power_maximum source cell gain emission hs hc hg he
    exact ⟨g₀, v₀, hg₀, hv₀, hstat, div_pos hpower hi,
      fun b u hb hu => div_le_div_of_nonneg_right (hmax b u hb hu) hi.le⟩
  · exact spectralWindowEfficiency_tendsto source cell gain emission incident g v hs hc hgap


end Coelestis.MaterialsResponse
