import Coelestis.QuantumFieldTheory.WeinbergWittenRotation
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
