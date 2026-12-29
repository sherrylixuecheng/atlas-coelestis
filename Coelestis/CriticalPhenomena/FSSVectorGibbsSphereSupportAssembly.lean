import Coelestis.CriticalPhenomena.FSSVectorSpecificationAssembly

/-!
# CP-18 · Unit-sphere support of vector-spin Gibbs laws

A unit-spin prior is supported on the unit sphere inside the ambient spin
cube. Resampling one site with the FSS kernel assigns zero mass to the
event that this site lies off the sphere, irrespective of the exterior
configuration. The Gibbs equation and countability of the lattice give
simultaneous sphere support at all sites for every Gibbs probability law.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The single-spin prior pushed into the spin cube is supported on its unit sphere. -/
theorem fssIV_singleSite_ae_unitSpin {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) :
    ∀ᵐ u ∂fssIVSingleSite μ₀ σ, ∑ k, (u k : ℝ) ^ 2 = 1 := by
  classical
  let V := Fin N → Set.Icc (-1 : ℝ) 1
  have hNorm : Measurable (fun u : V => ∑ k, (u k : ℝ) ^ 2) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_subtypeVal.comp (measurable_pi_apply k)).pow_const 2
  rw [ae_iff]
  have hBad : MeasurableSet {u : V | ¬ (∑ k, (u k : ℝ) ^ 2) = 1} :=
    (measurableSet_eq_fun hNorm measurable_const).compl
  rw [fssIVSingleSite, Measure.map_apply (fssIV_measurable_clampSpin hσm) hBad]
  have hEmpty :
      (fun (s : S) k => fssIVClamp (σ s k)) ⁻¹'
        {u : V | ¬ (∑ k, (u k : ℝ) ^ 2) = 1} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    apply hs
    change (∑ k, (fssIVClamp (σ s k) : ℝ) ^ 2) = 1
    have hClamp (k : Fin N) : (fssIVClamp (σ s k) : ℝ) = σ s k :=
      fssIV_clamp_val (fssIV_abs_le_one hUnit s k)
    simp_rw [hClamp]
    exact hUnit s
  rw [hEmpty, measure_empty]

/-- For a specification realizing the FSS box kernels, every Gibbs probability
law is supported on unit spins simultaneously at all sites. -/
theorem fssIV_vectorGibbs_ae_unitSpin {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    (β : ℝ) (γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1))
    (hKernel : ∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N)
      (A : Set (fssIVConfig d N)), MeasurableSet A →
        (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η)
    (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ] (hGibbs : γ.IsGibbsMeasure μ) :
    ∀ᵐ ω ∂μ, ∀ z, ∑ k, (ω z k : ℝ) ^ 2 = 1 := by
  classical
  rw [ae_all_iff]
  intro z
  let Λ : Finset (Fin d → ℤ) := {z}
  have hz : z ∈ Λ := Finset.mem_singleton_self z
  let i : Λ := ⟨z, hz⟩
  let V := Fin N → Set.Icc (-1 : ℝ) 1
  let B : Set V := {u | ¬ (∑ k, (u k : ℝ) ^ 2) = 1}
  let A : Set (fssIVConfig d N) := {ω | ¬ (∑ k, (ω z k : ℝ) ^ 2) = 1}
  have hNorm : Measurable (fun u : V => ∑ k, (u k : ℝ) ^ 2) := by
    refine Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_subtypeVal.comp (measurable_pi_apply k)).pow_const 2
  have hB : MeasurableSet B := (measurableSet_eq_fun hNorm measurable_const).compl
  have hA : MeasurableSet A := hB.preimage (measurable_pi_apply z)
  have hBnull : fssIVSingleSite μ₀ σ B = 0 :=
    ae_iff.mp (fssIV_singleSite_ae_unitSpin μ₀ hσm hUnit)
  letI : IsFiniteMeasure (fssIVSingleSite μ₀ σ) := fssIV_singleSite_finite μ₀ σ
  have hPrior : ∀ᵐ b ∂fssIVBoxPrior μ₀ σ Λ, b i ∉ B := by
    change ∀ᵐ b ∂fssIVBoxPrior μ₀ σ Λ, b ∉ {b : Λ → V | b i ∈ B}
    rw [← measure_eq_zero_iff_ae_notMem]
    change Measure.pi (fun _ : Λ => fssIVSingleSite μ₀ σ) ((fun b => b i) ⁻¹' B) = 0
    exact Measure.pi_eval_preimage_null (fun _ : Λ => fssIVSingleSite μ₀ σ) (i := i) hBnull
  have hNull (η : fssIVConfig d N) : γ Λ η A = 0 := by
    have hNum :
        (∫ b, (A.indicator (1 : fssIVConfig d N → ℝ)) (Function.updateFinset η Λ b) *
          Real.exp (-fssIVBoxEnergy β Λ (Function.updateFinset η Λ b))
          ∂fssIVBoxPrior μ₀ σ Λ) = 0 := by
      calc
        _ = ∫ _b : Λ → V, (0 : ℝ) ∂fssIVBoxPrior μ₀ σ Λ := by
          apply integral_congr_ae
          filter_upwards [hPrior] with b hb
          have hUpdate : Function.updateFinset η Λ b z = b i := by
            simp only [Function.updateFinset, dite_eq_left hz, i]
          have hOutside : Function.updateFinset η Λ b ∉ A := by
            change ¬ (Function.updateFinset η Λ b z ∈ B)
            rwa [hUpdate]
          rw [Set.indicator_of_notMem hOutside, zero_mul]
        _ = 0 := integral_zero _ _
    have hZero : (γ Λ η A).toReal = 0 := by
      rw [hKernel Λ η A hA, fssIVBoxKernel, hNum, zero_div]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hZero).resolve_right (measure_ne_top _ _)
  have hBind :=
    (Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob (γ := γ)).1 hGibbs Λ
  apply ae_iff.mpr
  change μ A = 0
  rw [← hBind, Measure.bind_apply hA (γ.measurable_kernel_toMeasure Λ).aemeasurable]
  simp only [hNull, lintegral_zero]

end Coelestis.CriticalPhenomena
