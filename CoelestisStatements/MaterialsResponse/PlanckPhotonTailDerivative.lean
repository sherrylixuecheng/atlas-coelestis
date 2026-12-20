import CoelestisStatements.MaterialsResponse.ShockleyQueisserGlobalMaximum

/-!
# MR-15 analytic foundation · full Planck photon tails

For positive temperature, the full photon tail is continuous and antitone on
the nonnegative gap axis and remains strictly positive. These are the analytic
properties needed for the compactness part of the detailed-balance argument.
No derivative with respect to the gap, interior optimizer, or numerical value
is asserted here.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem continuousOn_planckPhotonSpectrum (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    ContinuousOn (planckPhotonSpectrum T) (Ici g) := by
  sorry

theorem planckPhotonTail_properties (T : ℝ) (hT : 0 < T) :
    ContinuousOn (sqPhotonTail T) (Ici 0) ∧
      AntitoneOn (sqPhotonTail T) (Ici 0) ∧
      ∀ g : ℝ, 0 ≤ g → 0 < sqPhotonTail T g := by
  sorry

end Coelestis.MaterialsResponse
