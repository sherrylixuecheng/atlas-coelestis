import CoelestisStatements.QuantumFieldTheory.WeinbergWittenRotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# QF-22 · Recovering a forward charge by localized packets

A continuous reduced current component takes the value of the conserved
charge on the diagonal if its normalized packet averages equal that
charge and their momentum support shrinks to the given momentum.
Covariant off-diagonal amplitudes approaching that momentum then obey
the helicity bound when the recovered charge is nonzero. The packet
sum rule is supplied as the action of a conserved charge, together with
continuity of the reduced kernel and the equality to its transported
off-diagonal component. Distributional current normalization and the
physical Lorentz representation are additional inputs to that sum rule.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- A normalized packet charge identifies the forward value of a continuous kernel. -/
theorem forward_value_of_localized_charge_packets {P : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] (μ : ℕ → Measure P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p : P) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x p < ρ n)
    (J : P → ℂ) (hJ : ContinuousAt J p) (hInt : ∀ n, Integrable J (μ n))
    (q : ℂ) (hCharge : ∀ n, ∫ x, J x ∂μ n = q) :
    J p = q := by
  sorry

/-- A nonzero charge supplied by the packet sum rule enforces the rank bound. -/
theorem weinberg_witten_localized_packet_bound {P : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] {r : ℕ} (m : ℤ) (μ : ℕ → Measure P)
    (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p : P) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x p < ρ n)
    (J : P → ℂ) (hJ : ContinuousAt J p) (hInt : ∀ n, Integrable J (μ n))
    (q : ℂ) (hq : q ≠ 0) (hCharge : ∀ n, ∫ x, J x ∂μ n = q)
    (p' : ℕ → P) (hp' : Tendsto p' atTop (𝓝 p))
    (A : ℕ → (Fin r → Fin 4) → ℂ)
    (component : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ))
    (hCov : ∀ n θ a, axialRotationPhase m θ * A n a =
      axialRotationPhase (axialTensorWeight a) θ * A n a)
    (hOffDiagonal : ∀ n, component n (A n) = J (p' n)) :
    |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
