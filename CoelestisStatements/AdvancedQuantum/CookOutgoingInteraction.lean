import Mathlib
import CoelestisStatements.AdvancedQuantum.LippmannSchwinger

/-!
# QA-15 · A concrete outgoing interaction on the line

Use cycles per unit length as in CookFreePacketSmoothing. For the free
operator −∂²/(2π)² and energy k² the outgoing kernel of (k² − H₀)⁻¹
is −iπ exp(2πik|x−y|)/k. Integrating it against an L¹ potential and
a bounded continuous state gives a continuous bounded function. The
operator bound π‖V‖₁/k permits the existing Born theorem to be used on
an entire momentum interval above a positive threshold.
-/

set_option autoImplicit false
open MeasureTheory Real
open scoped BoundedContinuousFunction
namespace Coelestis.AdvancedQuantum

noncomputable def cookOutgoing (k x y : ℝ) : ℂ :=
  (-Complex.I * (π : ℂ) / k) *
    Complex.exp (((2 * π * k * |x-y| : ℝ) : ℂ) * Complex.I)

noncomputable def cookInteraction (V : ℝ → ℝ) (k : ℝ) (u : ℝ →ᵇ ℂ) (x : ℝ) : ℂ :=
  ∫ y, cookOutgoing k x y * (V y : ℂ) * u y

theorem cook_outgoing_norm {k : ℝ} (hk : 0 < k) (x y : ℝ) :
    ‖cookOutgoing k x y‖ = π / k := by
  sorry

theorem cook_interaction_integrand {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) (x : ℝ) :
    Integrable (fun y => cookOutgoing k x y * (V y : ℂ) * u y) ∧
    ∀ y, ‖cookOutgoing k x y * (V y : ℂ) * u y‖ ≤ π / k * |V y| * ‖u‖ := by
  sorry

theorem cook_interaction_continuous {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) : Continuous (cookInteraction V k u) := by
  sorry

theorem cook_interaction_bound {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) (u : ℝ →ᵇ ℂ) (x : ℝ) :
    ‖cookInteraction V k u x‖ ≤ π / k * (∫ y, |V y|) * ‖u‖ := by
  sorry

theorem cook_interaction_operator {V : ℝ → ℝ} (hv : Integrable V)
    {k : ℝ} (hk : 0 < k) :
    ∃ T : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ),
      (∀ u x, T u x = cookInteraction V k u x) ∧ ‖T‖ ≤ π / k * (∫ y, |V y|) := by
  sorry

theorem cook_outgoing_solution {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k)
    (hweak : π * (∫ y, |V y|) < a) (φ : ℝ →ᵇ ℂ) :
    ∃! u : ℝ →ᵇ ℂ, ∀ x, u x = φ x + cookInteraction V k u x := by
  sorry

theorem cook_outgoing_amplitude {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k)
    (hweak : π * (∫ y, |V y|) < a) (φ u : ℝ →ᵇ ℂ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) (hu : ∀ x, u x = φ x + cookInteraction V k u x) :
    ‖u‖ ≤ a / (a - π * (∫ y, |V y|)) := by
  sorry

end Coelestis.AdvancedQuantum
