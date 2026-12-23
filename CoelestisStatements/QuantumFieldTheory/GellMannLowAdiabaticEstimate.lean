import Mathlib

/-!
# QF-31 · Noncommuting adiabatic comparison by integration by parts

The physical propagator solves the fast equation, and the inverse comparison
propagator includes the transport correction. If that correction is a
commutator with the instantaneous generator, differentiating its commutator
primitive gives a first-order error bound on a finite switching interval.
The proof does not require the fast generators at different times to commute.
A separate calculation identifies the projection transport correction from
the differentiated projection equation. A split two-band model has an
explicit primitive given by the inverse gap. The comparison evolution
transports the moving projection exactly. General gapped paths and the
infinite incoming limit are separate steps.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.QuantumFieldTheory

/-- The Kato correction intertwines the derivative of an idempotent. -/
theorem gellMannLow_projection_transport {B : Type*} [Ring B]
    (P dP : B) (hP : P * P = P) (hdP : dP * P + P * dP = dP) :
    (dP * P - P * dP) * P - P * (dP * P - P * dP) = dP := by
  sorry

/-- In a split two-band generator the inverse gap gives an explicit commutator primitive. -/
theorem gellMannLow_twoBand_primitive {B : Type*} [Ring B] [Algebra ℝ B]
    (P dP : B) (a b : ℝ) (hGap : b - a ≠ 0) :
    let H := a • P + b • (1 - P)
    let X := (b - a)⁻¹ • dP
    H * X - X * H = dP * P - P * dP := by
  sorry

/-- The comparison evolution differs from the physical one by a bounded term of order ε. -/
theorem gellMannLow_adiabatic_comparison {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (U Y H K X dX : ℝ → B) (ε T C D : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((ε⁻¹ • H t) * U t) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (-(Y t * (ε⁻¹ • H t + K t))) t)
    (hX : ∀ t ∈ Icc 0 T, HasDerivAt X (dX t) t)
    (hComm : ∀ t ∈ Icc 0 T, H t * X t - X t * H t = K t)
    (hStart : Y 0 * U 0 = 1)
    (hInt : IntervalIntegrable (fun t => Y t * (dX t - K t * X t) * U t) volume 0 T)
    (hKernel : ∀ t ∈ Icc 0 T, ‖Y t * (dX t - K t * X t) * U t‖ ≤ C)
    (hBoundary : ‖Y T * X T * U T - Y 0 * X 0 * U 0‖ ≤ D) :
    ‖Y T * U T - 1‖ ≤ ε * (D + C * T) := by
  sorry

/-- The comparison evolution exactly transports the supplied instantaneous projection. -/
theorem gellMannLow_comparison_transports {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (V Y H K P dP : ℝ → B) (T : ℝ) (hT : 0 ≤ T)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V ((H t + K t) * V t) t)
    (hY : ∀ t ∈ Icc 0 T, HasDerivAt Y (-(Y t * (H t + K t))) t)
    (hP : ∀ t ∈ Icc 0 T, HasDerivAt P (dP t) t)
    (hComm : ∀ t ∈ Icc 0 T, Commute (H t) (P t))
    (hK : ∀ t ∈ Icc 0 T, K t * P t - P t * K t = dP t)
    (hV₀ : V 0 = 1) (hY₀ : Y 0 = 1) :
    Y T * P T * V T = P 0 := by
  sorry

end Coelestis.QuantumFieldTheory
