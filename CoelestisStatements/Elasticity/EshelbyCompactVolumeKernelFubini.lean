import CoelestisStatements.Elasticity.EshelbyEllipsoidCoulombContinuity
import Mathlib.MeasureTheory.Integral.Prod

/-! # EA-14 · Joint integrability for testing compact-source volume potentials -/

set_option autoImplicit false

open LiebThirring MeasureTheory

namespace Coelestis.Elasticity

/-- A locally integrable kernel times a compactly supported test is jointly integrable for a compact source. -/
theorem eshelby_compact_volume_kernel_test_integrable (K : Set Position) (hK : IsCompact K)
    (f φ : Position → ℝ) (hf : LocallyIntegrable f) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun p : Position × Position => f (p.1 - p.2) * φ p.1)
      (volume.prod (volume.restrict K)) := by
  sorry

end Coelestis.Elasticity
