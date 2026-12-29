import Coelestis.CriticalPhenomena.FSSInfiniteVolumeBoxDLR
import Coelestis.CriticalPhenomena.FSSVectorBoxEnergyAssembly
import GibbsMeasure.Potential.FiniteReference

/-!
# CP-18 · The vector-spin DLR specification

The finite-volume reference kernel pushes the product spin prior through the
same interior update as the FSS box kernel. The vector Hamiltonian identity
therefore identifies the two Boltzmann factors. The existing positive FSS
partition function supplies admissibility for the vendored finite-range
specification with the pushed single-spin prior.

The resulting specification evaluates each Borel event by the FSS kernel of
its indicator. Consequently any probability law obeying the FSS bounded
measurable DLR equations is a Gibbs measure for that specification.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The vector FSS box kernel induces a specification in the vendored Gibbs
interface, and the FSS DLR identity makes a probability law Gibbs for it. -/
theorem fssIV_exists_vectorSpecification {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ) :
    ∃ γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1),
      (∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) (A : Set (fssIVConfig d N)),
        MeasurableSet A → (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η) ∧
      ∀ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ →
        (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
          ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
          (∫ ω, F ω ∂μ) = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ) →
        γ.IsGibbsMeasure μ := by
  classical
  let X := Fin d → ℤ
  let V := Fin N → Set.Icc (-1 : ℝ) 1
  let Φ := fssIVVectorPotential d N β
  let bond (u v : V) : ℝ := β / 2 * ∑ k, ((u k : ℝ) - (v k : ℝ)) ^ 2
  have hBond : Measurable (Function.uncurry bond) := by
    change Measurable (fun p : V × V => β / 2 * ∑ k, ((p.1 k : ℝ) - (p.2 k : ℝ)) ^ 2)
    refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) _
    have hCoord : Measurable (fun u : V => (u k : ℝ)) :=
      measurable_subtypeVal.comp (measurable_pi_apply k)
    exact ((hCoord.comp measurable_fst).sub (hCoord.comp measurable_snd)).pow_const 2
  letI : Potential.IsPotential Φ :=
    Potential.isPotential_nearestNeighbourSym (latticeGraph d) hBond
  letI : Potential.IsFiniteRange Φ :=
    Potential.isFiniteRange_nearestNeighbourSym (latticeGraph d) bond
  let ref : Measure V := fssIVSingleSite μ₀ σ
  letI : IsFiniteMeasure ref := fssIV_singleSite_finite μ₀ σ
  letI : NeZero ref :=
    ⟨(Measure.map_ne_zero_iff (fssIV_measurable_clampSpin hσm).aemeasurable).2 (NeZero.ne μ₀)⟩
  let prior (Λ : Finset X) : Measure (Λ → V) := fssIVBoxPrior μ₀ σ Λ
  let upd (Λ : Finset X) (η : X → V) (b : Λ → V) : X → V := Function.updateFinset η Λ b
  have hUpdate (Λ : Finset X) (η : X → V) : Continuous (upd Λ η) :=
    (fssBox_continuous_update (N := N) Λ).comp (continuous_const.prodMk continuous_id)
  have hRef (Λ : Finset X) (η : X → V) :
      Specification.sigmaFiniteLambdaFun ref Λ η = (prior Λ).map (upd Λ η) := by
    have hJuxt : juxt (Λ := (Λ : Set X)) η = upd Λ η := by
      funext b x
      by_cases hx : x ∈ Λ <;> simp [upd, juxt, Function.updateFinset, hx]
    have hPrior : (Measure.pi fun _ : Λ => ref) = prior Λ := rfl
    rw [Specification.sigmaFiniteLambdaFun_apply_eq_map, hJuxt, hPrior]
  let weight (Λ : Finset X) (ω : X → V) : ℝ := Real.exp (-fssIVBoxEnergy β Λ ω)
  let den (Λ : Finset X) (η : X → V) : ℝ := ∫ b, weight Λ (upd Λ η b) ∂prior Λ
  have hWeight (Λ : Finset X) : Continuous (weight Λ) :=
    Real.continuous_exp.comp (fssBox_energy_continuous β Λ).neg
  have hWeightInt (Λ : Finset X) (η : X → V) :
      Integrable (fun b => weight Λ (upd Λ η b)) (prior Λ) :=
    fssBox_prior_integrable μ₀ σ Λ ((hWeight Λ).comp (hUpdate Λ η))
  have hDen (Λ : Finset X) (η : X → V) : 0 < den Λ η :=
    fssBox_den_pos μ₀ hσm β Λ η
  have hBoltz (Λ : Finset X) (ω : X → V) :
      Φ.boltzmannFactor 1 Λ ω = ENNReal.ofReal (weight Λ ω) := by
    change ENNReal.ofReal (Real.exp (-(1 : ℝ) * (fssIVVectorPotential d N β).hamiltonian Λ ω)) =
      ENNReal.ofReal (Real.exp (-fssIVBoxEnergy β Λ ω))
    rw [← fssIVBoxEnergy_eq_vectorHamiltonian β Λ ω, neg_mul, one_mul]
  have hBoltzMeas (Λ : Finset X) : Measurable (Φ.boltzmannFactor 1 Λ) :=
    Potential.measurable_boltzmannFactor (Φ := Φ) 1 Λ
  have hZ (Λ : Finset X) (η : X → V) :
      Specification.sigmaFiniteLambdaZ ref (Φ.boltzmannFactor 1) Λ η =
        ENNReal.ofReal (den Λ η) := by
    rw [Specification.sigmaFiniteLambdaZ, hRef, lintegral_map (hBoltzMeas Λ) (hUpdate Λ η).measurable]
    simp_rw [hBoltz]
    exact (ofReal_integral_eq_lintegral_ofReal (hWeightInt Λ η)
      (Filter.Eventually.of_forall fun b => (Real.exp_pos _).le)).symm
  have hAdmissible : Specification.IsSigmaFiniteLambdaAdmissible ref (Φ.boltzmannFactor 1) := by
    intro Λ η
    rw [hZ]
    exact ⟨(ENNReal.ofReal_pos.mpr (hDen Λ η)).ne', ENNReal.ofReal_ne_top⟩
  let γ := Potential.gibbsSpecificationOfSigmaFiniteAdmissible Φ ref 1 hAdmissible
  have hApply (Λ : Finset X) (η : X → V) (A : Set (X → V)) (hA : MeasurableSet A) :
      (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η := by
    let F : (X → V) → ℝ := A.indicator 1
    let Num (b : Λ → V) := F (upd Λ η b) * weight Λ (upd Λ η b)
    have hFm : Measurable F := measurable_const.indicator hA
    have hF_nonneg (ω : X → V) : 0 ≤ F ω := by
      by_cases hω : ω ∈ A <;> simp [F, hω]
    have hF_le (ω : X → V) : F ω ≤ 1 := by
      by_cases hω : ω ∈ A <;> simp [F, hω]
    have hNum_nonneg (b : Λ → V) : 0 ≤ Num b :=
      mul_nonneg (hF_nonneg _) (Real.exp_pos _).le
    have hNumInt : Integrable Num (prior Λ) := by
      refine (hWeightInt Λ η).mono'
        (((hFm.comp (hUpdate Λ η).measurable).mul
          ((hWeight Λ).measurable.comp (hUpdate Λ η).measurable)).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun b => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hNum_nonneg b)]
      simpa only [Num, one_mul] using
        mul_le_mul_of_nonneg_right (hF_le (upd Λ η b)) (show 0 ≤ weight Λ (upd Λ η b) from
          (Real.exp_pos _).le)
    have hNum :
        (∫⁻ ω in A, Φ.boltzmannFactor 1 Λ ω ∂Specification.sigmaFiniteLambdaFun ref Λ η) =
          ENNReal.ofReal (∫ b, Num b ∂prior Λ) := by
      rw [← lintegral_indicator hA, hRef,
        lintegral_map ((hBoltzMeas Λ).indicator hA) (hUpdate Λ η).measurable,
        ofReal_integral_eq_lintegral_ofReal hNumInt (Filter.Eventually.of_forall hNum_nonneg)]
      refine lintegral_congr fun b => ?_
      change A.indicator (Φ.boltzmannFactor 1 Λ) (upd Λ η b) = ENNReal.ofReal (Num b)
      by_cases hb : upd Λ η b ∈ A
      · rw [Set.indicator_of_mem hb, hBoltz]
        simp [Num, F, hb]
      · rw [Set.indicator_of_notMem hb]
        simp [Num, F, hb]
    have hγ := Potential.gibbsSpecificationOfSigmaFiniteAdmissible_apply_set
      Φ ref 1 hAdmissible Λ η hA
    change (γ Λ η A).toReal = _
    rw [hγ, hZ, hNum, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hDen Λ η).le,
      ENNReal.toReal_ofReal (integral_nonneg hNum_nonneg)]
    change (den Λ η)⁻¹ * (∫ b, Num b ∂prior Λ) =
      (∫ b, Num b ∂prior Λ) / den Λ η
    rw [div_eq_mul_inv, mul_comm]
  refine ⟨γ, hApply, fun μ hProb hDLR => ?_⟩
  letI : IsProbabilityMeasure μ := hProb
  refine (Specification.isGibbsMeasure_iff_forall_bind_eq_of_prob (γ := γ)).2 fun Λ => ?_
  ext A hA
  let F : (X → V) → ℝ := A.indicator 1
  have hF : Measurable F := measurable_const.indicator hA
  have hBound (ω : X → V) : |F ω| ≤ 1 := by
    by_cases hω : ω ∈ A <;> simp [F, hω]
  have hBox := hDLR Λ F hF 1 hBound
  change (∫ ω, A.indicator (1 : (X → V) → ℝ) ω ∂μ) =
    ∫ ω, fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) ω ∂μ at hBox
  simp_rw [← hApply Λ _ A hA, integral_indicator_one hA, measureReal_def] at hBox
  have hKernel : Measurable (fun ω => γ Λ ω A) :=
    (Measure.measurable_coe hA).comp (γ.measurable_kernel_toMeasure Λ)
  have hFiniteKernel : ∀ᵐ ω ∂μ, γ Λ ω A < ∞ :=
    ae_of_all _ fun ω => measure_lt_top (γ Λ ω) A
  rw [integral_toReal hKernel.aemeasurable hFiniteKernel,
    ← Measure.bind_apply hA (γ.measurable_kernel_toMeasure Λ).aemeasurable] at hBox
  have hMass : μ.bind (γ Λ) Set.univ = 1 := by
    rw [Measure.bind_apply MeasurableSet.univ (γ.measurable_kernel_toMeasure Λ).aemeasurable]
    simp
  have hFinite : μ.bind (γ Λ) A ≠ ∞ :=
    ne_of_lt ((measure_mono (Set.subset_univ A)).trans_lt (hMass ▸ ENNReal.one_lt_top))
  exact (ENNReal.toReal_eq_toReal_iff' hFinite (measure_ne_top μ A)).1 hBox.symm

end Coelestis.CriticalPhenomena
