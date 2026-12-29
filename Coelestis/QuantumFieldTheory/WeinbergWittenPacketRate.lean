import Coelestis.QuantumFieldTheory.WeinbergWittenPacketCharge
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
  let B := Metric.closedBall p ρ
  let D (x : P) := J x - J p
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hD : Integrable D μ := hInt.sub (integrable_const _)
  have hMean : (∫ x, D x ∂μ) = (∫ x, J x ∂μ) - J p := by
    change (∫ x, J x - J p ∂μ) = _
    rw [integral_sub hInt (integrable_const _), integral_const]
    simp [Measure.real]
  have hCore : ‖∫ x in B, D x ∂μ‖ ≤ L * ρ ^ α := by
    have hCore' : ‖∫ x in B, D x ∂μ‖ ≤ (L * ρ ^ α) * μ.real B := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top μ B)
      intro x hx
      exact (hLocal x hx).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hx hα) hL)
    exact hCore'.trans
      (mul_le_of_le_one_right (mul_nonneg hL (Real.rpow_nonneg hρ _)) measureReal_le_one)
  have hOutside : ‖∫ x in Bᶜ, D x ∂μ‖ ≤ M * μ.real Bᶜ :=
    norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μ Bᶜ) hTail
  have hCenter : ‖J p - ∫ x, J x ∂μ‖ ≤ L * ρ ^ α + M * μ.real Bᶜ := by
    rw [norm_sub_rev, ← hMean, ← integral_add_compl hB hD]
    exact (norm_add_le _ _).trans (add_le_add hCore hOutside)
  have hTriangle := dist_triangle (J p) (∫ x, J x ∂μ) q
  simp only [dist_eq_norm] at hTriangle
  exact hTriangle.trans (add_le_add hCenter hReadout)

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
  have hScale (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => L * f n ^ α) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hf
    simpa only [Function.comp_def, Real.zero_rpow hα.ne', mul_zero] using h.const_mul L
  have hBudget (n : ℕ) :
      ‖J p - q‖ ≤ L * ρ n ^ α + M * (μ n).real (Metric.closedBall p (ρ n))ᶜ := by
    let := hμ n
    have hNear (x : P) (hx : x ∈ Metric.closedBall p (ρ n)) :
        ‖J x - J p‖ ≤ L * dist x p ^ α :=
      hLocal x ((Metric.mem_closedBall.mp hx).trans (hRadius n).2)
    have hReadout : ‖(∫ x, J x ∂μ n) - q‖ ≤ 0 := by rw [hCharge n, sub_self, norm_zero]
    simpa only [add_zero] using
      forward_packet_charge_holder_error (μ n) p (ρ n) α L M 0 (hRadius n).1 hα.le hL J
        (hInt n) hNear (hTail n) q hReadout
  have hBudgetLimit : Tendsto (fun n => L * ρ n ^ α +
      M * (μ n).real (Metric.closedBall p (ρ n))ᶜ) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hScale ρ hρ).add (hMass.const_mul M)
  have hValue : J p = q :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto' hBudgetLimit hBudget) (norm_nonneg _)))
  let A (n : ℕ) (a : Fin r → Fin 4) := ⟪bra n, current a (ket n)⟫_ℂ
  have hRate (n : ℕ) : ‖component n (A n) - q‖ ≤ L * σ n ^ α := by
    change ‖component n (fun a => ⟪bra n, current a (ket n)⟫_ℂ) - q‖ ≤ _
    rw [hSample n, ← hValue]
    exact (hLocal (p' n) ((hApproach n).1.trans (hApproach n).2)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hApproach n).1 hα.le) hL)
  have hLimit : Tendsto (fun n => component n (A n)) atTop (𝓝 q) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hRate (hScale σ hσ))
  let diag : ℂ →ₗ[ℂ] ((Fin r → Fin 4) → ℂ) :=
    { toFun := fun z _ => z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hDiag : Continuous diag := continuous_pi fun _ => continuous_id
  have hCov (n : ℕ) (θ : ℝ) (a : Fin r → Fin 4) :
      axialRotationPhase m θ * A n a = axialRotationPhase (axialTensorWeight a) θ * A n a :=
    axial_amplitude_covariance_of_operator m U current (ket n) (bra n) hOperator
      (hKet n) (hBra n) θ a
  exact ⟨hValue, hRate, hLimit, weinberg_witten_forward_weight_bound m A
    (fun n => diag.comp (component n)) (diag q) hCov ((hDiag.tendsto q).comp hLimit)
    (fun h => hq (congrFun h (fun _ => 0)))⟩

end Coelestis.QuantumFieldTheory
