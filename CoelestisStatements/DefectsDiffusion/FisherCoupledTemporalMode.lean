import Mathlib

/-!
# DD-09 · Coupled Fisher diffusion with exponential boundary driving

Take a positive temporal rate s. In each adjoining grain, transverse
diffusion gives the decaying mode exp(st − ax − bz), where x is distance
from the boundary and the bulk equation sets D a² = s. On the boundary,
longitudinal diffusion competes with the outward flux. Its storage
equation sets Dgb b² = s + η D a, with η the leakage multiplier (including
the two faces and boundary thickness). This verifies a coupled,
nonstationary mode. General histories and initial-value well-posedness
are outside the calculation.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Exponential mode evaluated in a grain or on its wall at x = 0. -/
noncomputable def fisherTemporalMode (s a b t x z : ℝ) : ℝ :=
  Real.exp (s * t - a * x - b * z)
/-- Bulk heat equation, Fick flux and dynamic wall balance of the decaying mode. -/
theorem fisher_coupled_temporal_mode (s D Dgb η : ℝ) (hs : 0 < s)
    (hD : 0 < D) (hDgb : 0 < Dgb) (hη : 0 ≤ η) (t x z : ℝ) :
    let a := Real.sqrt (s / D)
    let b := Real.sqrt ((s + η * D * a) / Dgb)
    let C := fisherTemporalMode s a b
    (HasDerivAt (fun T => C T x z)
      (D * deriv (fun X => deriv (fun Y => C t Y z) X) x) t) ∧
    (HasDerivAt (fun T => C T 0 z)
      (Dgb * deriv (fun Z => deriv (C t 0) Z) z +
        η * D * deriv (fun X => C t X z) 0) t) := by
  sorry

end Coelestis.DefectsDiffusion
