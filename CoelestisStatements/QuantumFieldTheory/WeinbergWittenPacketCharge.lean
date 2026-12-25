import CoelestisStatements.QuantumFieldTheory.WeinbergWittenRotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CoelestisStatements.QuantumFieldTheory.WeinbergWittenHelicityCovariance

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

/-!
## QF-98 · Weinberg–Witten packet bound from operator covariance and helicity states

Theory: the Weinberg–Witten selection rule. QF-98 assumed that the off-diagonal current
amplitudes `A a` are covariant under axial rotations, `e^{imθ} A a = e^{i w(a) θ} A a`. Here that
covariance is derived from its two physical sources:

* the rank-`r` tensor current transforms under the axial rotation `U(θ)` (a unitary on the
  one-particle Hilbert space) diagonally in the circular basis,
  `U(θ)⁻¹ J_a U(θ) = e^{i w(a) θ} J_a`, where `w(a) = axialTensorWeight a`;
* the ket and bra are helicity eigenstates moving in opposite directions along the axis, so
  `U(θ) ket = e^{i m θ/2} ket` and `U(θ) bra = e^{-i m θ/2} bra` with `m = 2h`.

The amplitude is the matrix element `A a = ⟪bra, J_a ket⟫`. Then
`conj(e^{-imθ/2}) e^{imθ/2} A a = e^{i w(a) θ} A a`, which is the covariance hypothesis of
QF-98 by `axial_back_to_back_bra_ket_phase`.

Setting: a complex inner-product space `H`, a family of linear isometric equivalences `U θ`,
bounded current components, and sequences of bra and ket states for the packet argument.

Not covered: the construction of `U(θ)` from a Poincaré representation, the derivation of the
helicity phases from the little group, the transformation law of `J` from Lorentz covariance of
a local current, and the packet sum rule (still the hypotheses of QF-98).

Proof sketch: insert `U θ` on both sides of the inner product, use unitarity and the operator
law, pull out the state phases with sesquilinearity, and apply the phase identity.

Catalogue: QF-98 (part of QF-22). Statement file: proofs are `sorry`.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate

namespace Coelestis.QuantumFieldTheory

/-- Operator covariance of a tensor current and helicity phases of back-to-back states give the
axial covariance of the matrix elements `⟪bra, J_a ket⟫`. -/
theorem axial_amplitude_covariance_of_operator {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {r : ℕ} (m : ℤ) (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (current : (Fin r → Fin 4) → H →L[ℂ] H) (ket bra : H)
    (hOperator : ∀ θ a x, (U θ).symm (current a (U θ x)) =
      axialRotationPhase (axialTensorWeight a) θ • current a x)
    (hKet : ∀ θ, U θ ket = axialRotationPhase m (θ / 2) • ket)
    (hBra : ∀ θ, U θ bra = axialRotationPhase m (-θ / 2) • bra) (θ : ℝ)
    (a : Fin r → Fin 4) :
    axialRotationPhase m θ * ⟪bra, current a ket⟫_ℂ =
      axialRotationPhase (axialTensorWeight a) θ * ⟪bra, current a ket⟫_ℂ := by
  sorry

/-- The Weinberg–Witten packet bound `|m| ≤ r`, with the amplitude covariance of QF-98 replaced
by the tensor transformation law of the current and the helicity phases of the states. -/
theorem weinberg_witten_localized_packet_bound_of_operator_covariance {P H : Type*}
    [PseudoMetricSpace P] [MeasurableSpace P] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r : ℕ} (m : ℤ) (μ : ℕ → Measure P)
    (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (p : P) (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x p < ρ n)
    (J : P → ℂ) (hJ : ContinuousAt J p) (hInt : ∀ n, Integrable J (μ n))
    (q : ℂ) (hq : q ≠ 0) (hCharge : ∀ n, ∫ x, J x ∂μ n = q)
    (p' : ℕ → P) (hp' : Tendsto p' atTop (𝓝 p))
    (U : ℝ → H ≃ₗᵢ[ℂ] H) (current : (Fin r → Fin 4) → H →L[ℂ] H) (ket bra : ℕ → H)
    (hOperator : ∀ θ a x, (U θ).symm (current a (U θ x)) =
      axialRotationPhase (axialTensorWeight a) θ • current a x)
    (hKet : ∀ n θ, U θ (ket n) = axialRotationPhase m (θ / 2) • ket n)
    (hBra : ∀ n θ, U θ (bra n) = axialRotationPhase m (-θ / 2) • bra n)
    (component : ℕ → (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ))
    (hOffDiagonal : ∀ n, component n (fun a => ⟪bra n, current a (ket n)⟫_ℂ) = J (p' n)) :
    |m| ≤ (r : ℤ) := by
  sorry

end Coelestis.QuantumFieldTheory
