import CoelestisStatements.MaterialsResponse.PlanckPhotonTailIntervalRepresentation
import CoelestisStatements.MaterialsResponse.ShockleyQueisserInfiniteSpectrum
import CoelestisStatements.MaterialsResponse.ShockleyQueisserParentAssembly

/-!
# MR-15 · Two-sided positive-gap derivative

The full Planck photon tail has an ordinary derivative at every positive gap;
the left side uses the reversed interval-integral representation.  Human
route: Shockley--Queisser detailed balance (1961),
https://doi.org/10.1063/1.1736034.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem planckPhotonTail_hasDerivAt_twoSided (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivAt (sqPhotonTail T) (-planckPhotonSpectrum T g) g := by
  sorry

theorem sqPower_hasDerivAt_gap_twoSided (source cell gain emission g v : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < g) :
    HasDerivAt (fun b : ℝ => sqPower source cell gain emission b v)
      (v * (-gain * planckPhotonSpectrum source g +
        emission * planckPhotonSpectrum cell g * (Real.exp v - 1))) g := by
  sorry

theorem sq_global_gap_endpoint_or_interior_stationarity_unconditional
    (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (g = 0 ∨
        gain * planckPhotonSpectrum source g =
          emission * planckPhotonSpectrum cell g * (Real.exp v - 1)) := by
  sorry

end Coelestis.MaterialsResponse
