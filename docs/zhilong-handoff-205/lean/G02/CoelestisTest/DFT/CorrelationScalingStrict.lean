import Coelestis.DFT.CorrelationScalingStrict
import Mathlib.Tactic.NormNum

/-!
# Tests for DF-08 · instance at the scale two

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.DFT

open Coelestis.DFT

open DFT.Continuum.General.Scaling QM.ManyBody.CoordinateScaling

/-- At `γ = 2` the gap is at least twice the kinetic excess of the minimizer at coupling `1/2`. -/
example {d : ℕ} (n : ℕ) (w : PairKernel d) (ρ : Site d → ℝ) (hBounded : BoundedSearch n w ρ 1)
    (s : Trial n w ρ) (hAttain : cost n w ρ 2⁻¹ s = functional n w ρ 2⁻¹) :
    2 * (s.val.kinetic - kineticEnergy n w ρ) ≤
      correlation n w (scaleDensity 2 ρ) - 2 * correlation n w ρ := by
  have h := correlation_scale_gap n w ρ (γ := 2) (by norm_num) hBounded s hAttain
  norm_num at h
  linarith

end CoelestisTest.DFT
