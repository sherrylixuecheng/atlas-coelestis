import Coelestis.DFT.HarrimanCumulativePhase

/-!
# Tests for DF-18 · the identity on the unit interval

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open MeasureTheory Set

/-- For the uniform density on `(0,1]` the cumulative function is the identity and the phases
are the Fourier modes. -/
example (k l : ℤ) :
    (∫ x in Ioc (0 : ℝ) 1, star (cumulativePhase id k x) * cumulativePhase id l x) =
      if k = l then 1 else 0 :=
  cumulativePhase_overlap (volume.restrict (Ioc (0 : ℝ) 1)) id aemeasurable_id Measure.map_id k l

end CoelestisTest.DFT
