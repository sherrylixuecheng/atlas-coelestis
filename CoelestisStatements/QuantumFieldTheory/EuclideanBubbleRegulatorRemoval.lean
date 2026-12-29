import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleInvariantContinuation

/-!
# Zero-momentum subtraction and regulator removal for the Euclidean scalar bubble (QF-32)

The zero-invariant subtraction cancels the constant log of the squared
Pauli–Villars mass. For an invariant with norm at most twice that squared
mass, the remaining equal-regulator-mass logarithm is uniformly bounded
on the Feynman parameter interval. Its integral tends to zero as the
regulator mass tends to positive infinity. The same result applies to
the actual four-dimensional Euclidean momentum integral at a spacelike
invariant, using its established equality with the parameter integral.

The complex statements concern values of the principal-log integral at
fixed invariant. Boundary-value limits and Lorentzian contours are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The physical log integral with its additive constant fixed at zero invariant. -/
noncomputable def euclideanBubbleZeroSubtracted (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (bubbleInvariantLog a b 0 - bubbleInvariantLog a b z)

/-- After zero-invariant subtraction the regulator error is bounded by
an explicit inverse-square estimate. The physical mass terms cancel. -/
theorem euclidean_bubble_pv_zero_subtracted_error (a b M : ℝ) (z : ℂ)
    (hM : 0 < M) (hz : ‖z‖ ≤ 2 * M ^ 2) :
    ‖(euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0) -
      euclideanBubbleZeroSubtracted a b z‖ ≤
      (Real.pi ^ 2 * (3 / 8) * ‖z‖) * (M ^ 2)⁻¹ := by
  sorry

/-- At fixed invariant the zero-subtracted analytic bubble has a limit
as the Pauli–Villars mass tends to positive infinity. -/
theorem euclidean_bubble_pv_zero_subtracted_tendsto (a b : ℝ) (z : ℂ) :
    Tendsto (fun M : ℝ ↦ euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0)
      atTop (𝓝 (euclideanBubbleZeroSubtracted a b z)) := by
  sorry

/-- For positive physical masses the difference of the actual regulated
four-dimensional Euclidean integrals converges to the subtracted log integral. -/
theorem euclidean_bubble_pv_spacelike_zero_subtracted_tendsto (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (p : EuclideanSpace ℝ (Fin 4)) :
    Tendsto (fun M : ℝ ↦
      (((∫ ℓ, euclideanBubblePV a b M p ℓ) -
        (∫ ℓ, euclideanBubblePV a b M 0 ℓ) : ℝ) : ℂ))
      atTop (𝓝 (euclideanBubbleZeroSubtracted a b ((-‖p‖ ^ 2 : ℝ) : ℂ))) := by
  sorry

end Coelestis.QuantumFieldTheory
