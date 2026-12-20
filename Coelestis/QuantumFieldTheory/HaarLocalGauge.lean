import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# QF-29 · Local gauge averaging with a Haar probability

At zero source a gauge-invariant configuration measure gives zero expectation
to any integrable orbit-centered observable. The local group may be infinite,
with normalized Haar measure, and the configuration space may already be
an infinite product. Fubini requires integrability of the joint observable.
Construction of invariant Gibbs measures and source removal are separate steps.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

/-- An invariant probability measure only sees the local Haar average of the observable. -/
theorem haar_localGauge_expectation_eq_average
    {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
    (haar : Measure G) [IsProbabilityMeasure haar] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → ℝ) (hInvariant : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hJoint : Integrable (fun p : G × Ω => A (p.1 • p.2)) (haar.prod μ)) :
    (∫ x, A x ∂μ) = ∫ x, (∫ g, A (g • x) ∂haar) ∂μ := by
  have hChange (g : G) : (∫ x, A (g • x) ∂μ) = ∫ x, A x ∂μ := by
    apply (hInvariant g).integral_comp _ A
    exact (⟨MulAction.toPerm g, (hInvariant g).measurable,
      by simpa [MulAction.toPerm] using (hInvariant g⁻¹).measurable⟩ : Ω ≃ᵐ Ω).measurableEmbedding
  calc
    (∫ x, A x ∂μ) = ∫ g, (∫ x, A (g • x) ∂μ) ∂haar := by simp [hChange]
    _ = ∫ x, (∫ g, A (g • x) ∂haar) ∂μ := integral_integral_swap hJoint

/-- Elitzur vanishing on a general configuration space under a local gauge symmetry. -/
theorem haar_localGauge_expectation_zero
    {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
    (haar : Measure G) [IsProbabilityMeasure haar] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A : Ω → ℝ) (hInvariant : ∀ g : G, MeasurePreserving (fun x : Ω => g • x) μ μ)
    (hJoint : Integrable (fun p : G × Ω => A (p.1 • p.2)) (haar.prod μ))
    (hCentered : ∀ᵐ x ∂μ, (∫ g, A (g • x) ∂haar) = 0) :
    ∫ x, A x ∂μ = 0 := by
  rw [haar_localGauge_expectation_eq_average haar μ A hInvariant hJoint]
  simpa using (integral_congr_ae hCentered :
    (∫ x, (∫ g, A (g • x) ∂haar) ∂μ) = ∫ _ : Ω, (0 : ℝ) ∂μ)

/-- A gauge-invariant observable has the same value after local Haar averaging. -/
theorem haar_localGauge_average_invariant
    {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Ω] [MulAction G Ω]
    (haar : Measure G) [IsProbabilityMeasure haar]
    (A : Ω → ℝ) (hOrbit : ∀ g : G, ∀ x : Ω, A (g • x) = A x) (x : Ω) :
    (∫ g, A (g • x) ∂haar) = A x := by
  simp_rw [hOrbit]
  simp

end Coelestis.QuantumFieldTheory
