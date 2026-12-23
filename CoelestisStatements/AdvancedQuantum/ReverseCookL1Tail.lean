import Mathlib
import CoelestisStatements.AdvancedQuantum.WaveOperatorRange

/-!
# QA-15 · Reverse Cook completeness from integrable comparison velocities

A reverse Cook orbit with an integrable derivative has a limit, even
without a pointwise power majorant. Such a bound on a sector-dense set
implies completeness of the supplied forward wave operator. No
short-range propagation or density theorem for a Schrödinger pair is assumed proved.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- The L¹ form of the reverse Cook condition. -/
theorem reverseCook_complete_of_integrable_velocity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ℝ → E ≃ₗᵢ[ℂ] F) (W : E →ₗᵢ[ℂ] F)
    (hForward : ∀ x, Tendsto (fun t => A t x) atTop (𝓝 (W x))) {D S : Set F}
    (hRange : Set.range W ⊆ S) (hDense : S ⊆ closure D)
    (hCook : ∀ y ∈ D, ∃ velocity : ℝ → E,
      IntegrableOn velocity (Ioi 1) ∧
      ∀ t > 1, HasDerivAt (fun s => (A s).symm y) (velocity t) t) :
    Set.range W = S := by
  sorry

end Coelestis.AdvancedQuantum
