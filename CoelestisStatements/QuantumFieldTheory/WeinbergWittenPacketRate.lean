import CoelestisStatements.QuantumFieldTheory.WeinbergWittenPacketCharge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# QF-242 · Hölder localization rates for the forward charge

The error of a probability packet splits into a local Hölder bound and a
tail mass times a bound on the deviation of the reduced kernel. Shrinking
packet radii and vanishing tail masses identify the forward value with the
supplied common charge. A quantitative approach to the same momentum then
gives convergence of contracted axial current amplitudes and the helicity
bound for a nonzero charge. The sum rule, the axial operator law, helicity
phases and the identification of the sampled contractions are inputs.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- The forward-charge error is bounded by the Hölder core estimate, bounded
tail contribution and readout error. The packet need not have compact support. -/
theorem forward_packet_charge_holder_error {P : Type*} [PseudoMetricSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P]
    (μ : Measure P) [IsProbabilityMeasure μ] (p : P) (ρ α L M ε : ℝ)
    (hρ : 0 ≤ ρ) (hα : 0 ≤ α) (hL : 0 ≤ L) (J : P → ℂ) (hInt : Integrable J μ)
    (hLocal : ∀ x ∈ Metric.closedBall p ρ, ‖J x - J p‖ ≤ L * dist x p ^ α)
    (hTail : ∀ᵐ x ∂μ, x ∉ Metric.closedBall p ρ → ‖J x - J p‖ ≤ M)
    (q : ℂ) (hReadout : ‖(∫ x, J x ∂μ) - q‖ ≤ ε) :
    ‖J p - q‖ ≤ L * ρ ^ α + M * μ.real (Metric.closedBall p ρ)ᶜ + ε := by
  sorry

/-- Concentration with a bounded tail and local Hölder control recovers the
nonzero forward limit and gives the doubled-helicity rank bound for the
supplied back-to-back operator amplitudes. -/
theorem weinberg_witten_holder_packet_bound {P H : Type*}
    [PseudoMetricSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ)
    (μ : ℕ → Measure P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p : P) (R α L M : ℝ) (hα : 0 < α) (hL : 0 ≤ L)
    (J : P → ℂ) (hInt : ∀ n, Integrable J (μ n))
    (hLocal : ∀ x ∈ Metric.closedBall p R, ‖J x - J p‖ ≤ L * dist x p ^ α)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hRadius : ∀ n, 0 ≤ ρ n ∧ ρ n ≤ R)
    (hTail : ∀ n, ∀ᵐ x ∂μ n, x ∉ Metric.closedBall p (ρ n) → ‖J x - J p‖ ≤ M)
    (hMass : Tendsto (fun n => (μ n).real (Metric.closedBall p (ρ n))ᶜ) atTop (𝓝 0))
    (q : ℂ) (hq : q ≠ 0) (hCharge : ∀ n, ∫ x, J x ∂μ n = q)
    (p' : ℕ → P) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop (𝓝 0))
    (hApproach : ∀ n, dist (p' n) p ≤ σ n ∧ σ n ≤ R)
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (current : (Fin r → Fin 4) → H →L[ℂ] H) (ket bra : ℕ → H)
    (hOperator : ∀ θ a x, (U θ).symm (current a (U θ x)) =
      axialRotationPhase (axialTensorWeight a) θ • current a x)
    (hKet : ∀ n θ, U θ (ket n) = axialRotationPhase m (θ / 2) • ket n)
    (hBra : ∀ n θ, U θ (bra n) = axialRotationPhase m (-θ / 2) • bra n)
    (component : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ))
    (hSample : ∀ n, component n (fun a => ⟪bra n, current a (ket n)⟫_ℂ) = J (p' n)) :
    J p = q ∧
      (∀ n, ‖component n (fun a => ⟪bra n, current a (ket n)⟫_ℂ) - q‖ ≤ L * σ n ^ α) ∧
      Tendsto (fun n => component n (fun a => ⟪bra n, current a (ket n)⟫_ℂ)) atTop (𝓝 q) ∧
      |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
