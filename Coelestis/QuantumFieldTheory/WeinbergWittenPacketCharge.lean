import Coelestis.QuantumFieldTheory.WeinbergWittenRotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Coelestis.QuantumFieldTheory.WeinbergWittenHelicityCovariance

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
  have hLimit : Tendsto (fun n => ∫ x, J x ∂μ n) atTop (𝓝 (J p)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hHalf : 0 < ε / 2 := by linarith
    obtain ⟨δ, hδ, hLocal⟩ := Metric.continuousAt_iff.1 hJ (ε / 2) hHalf
    filter_upwards [(tendsto_order.1 hρ).2 δ hδ] with n hn
    let := hμ n
    have hBound : ∀ᵐ x ∂μ n, ‖J x - J p‖ ≤ ε / 2 := by
      filter_upwards [hSupport n] with x hx
      exact le_of_lt (by simpa only [dist_eq_norm] using hLocal (hx.trans hn))
    have h := norm_integral_le_of_norm_le_const hBound
    rw [integral_sub (hInt n) (integrable_const _), integral_const] at h
    have hMass : (μ n).real univ = 1 := by simp [Measure.real]
    rw [hMass, one_smul, mul_one] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by linarith)
  have hConst : Tendsto (fun n => ∫ x, J x ∂μ n) atTop (𝓝 q) := by
    simpa only [hCharge] using (tendsto_const_nhds (x := q) (f := (atTop : Filter ℕ)))
  exact tendsto_nhds_unique hLimit hConst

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
  have hVal := forward_value_of_localized_charge_packets μ hμ p ρ hρ hSupport J hJ hInt q hCharge
  let diag : ℂ →ₗ[ℂ] ((Fin r → Fin 4) → ℂ) :=
    { toFun := fun z _ => z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hDiag : Continuous diag := continuous_pi fun _ => continuous_id
  have hForward : Tendsto (fun n => component n (A n)) atTop (𝓝 q) := by
    simpa only [hOffDiagonal, ← hVal, Function.comp_def] using hJ.tendsto.comp hp'
  exact weinberg_witten_forward_weight_bound m A (fun n => diag.comp (component n))
    (diag q) hCov ((hDiag.tendsto q).comp hForward) (fun h => hq (congrFun h (fun _ => 0)))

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

Catalogue: QF-98 (part of QF-22). Written by Claude Opus 5.5 medium.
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
  have hKey : ⟪U θ bra, current a (U θ ket)⟫_ℂ =
      axialRotationPhase (axialTensorWeight a) θ * ⟪bra, current a ket⟫_ℂ := by
    have hU : current a (U θ ket) = U θ ((U θ).symm (current a (U θ ket))) :=
      ((U θ).apply_symm_apply _).symm
    rw [hU, LinearIsometryEquiv.inner_map_map, hOperator, inner_smul_right]
  rw [hKet, hBra, map_smul, inner_smul_left, inner_smul_right] at hKey
  rw [← axial_back_to_back_bra_ket_phase m θ, ← hKey]
  ring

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
    |m| ≤ (r : ℤ) :=
  weinberg_witten_localized_packet_bound m μ hμ p ρ hρ hSupport J hJ hInt q hq hCharge p' hp'
    (fun n a => ⟪bra n, current a (ket n)⟫_ℂ) component
    (fun n θ a => axial_amplitude_covariance_of_operator m U current (ket n) (bra n) hOperator
      (hKet n) (hBra n) θ a)
    hOffDiagonal

end Coelestis.QuantumFieldTheory
