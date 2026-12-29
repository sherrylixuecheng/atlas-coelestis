import Coelestis.CriticalPhenomena.FSSInfiniteVolumeConditionedDLR
import Coelestis.CriticalPhenomena.FSSVectorSpecificationAssembly
import GibbsMeasure.Specification.InvariantDecomposition

/-!
# CP-18 · An extreme FSS Gibbs law with spontaneous magnetization

The low-temperature periodic limit gives a conditioned shift-invariant
Gibbs law with nonzero magnetization. Its ergodic decomposition uses the
same vector FSS specification. At least one extreme component must have
nonzero mean spin, since the one-site spin expectation averages over the
decomposition.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure ProbabilityTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The vector FSS specification has an extreme shift-invariant probability
law whose true one-site magnetization is nonzero under the FSS infrared
low-temperature bound. -/
theorem fssIV_exists_extremeGibbs_nonzero_magnetization
    {d N : ℕ} (hd : 3 ≤ d) {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) :
    ∃ γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1),
      (∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) (A : Set (fssIVConfig d N)),
        MeasurableSet A → (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η) ∧
      ∃ (ν : Measure (fssIVConfig d N)) (k : Fin N),
        ν ∈ (invariantG γ (shiftGroup (Fin d → ℤ)
          (Fin N → Set.Icc (-1 : ℝ) 1))).extremePoints ℝ≥0∞ ∧
        ∫ ω, (ω 0 k : ℝ) ∂ν ≠ 0 := by
  classical
  let X := Fin d → ℤ
  let V := Fin N → Set.Icc (-1 : ℝ) 1
  have hd' : 0 < d := by omega
  letI : Infinite X :=
    Infinite.of_surjective (fun x : X => x ⟨0, hd'⟩) (fun i => ⟨fun _ => i, rfl⟩)
  obtain ⟨γ, hKernel, hGibbs⟩ := fssIV_exists_vectorSpecification (d := d) μ₀ hσm β
  let laws := invariantG γ (shiftGroup X V)
  obtain ⟨φ, hφ, μ, hProb, hWeak, hLRO⟩ :=
    fssIVTorusGibbs_infiniteVolumeLRO hd μ₀ hσm hUnit hβ hLarge
  letI : IsProbabilityMeasure μ := hProb
  obtain ⟨k, A, _, hApos, _, hShift, hMean, hDLR⟩ :=
    fssIVLimit_condGibbs hd' μ₀ hσm hUnit hβ.le φ hφ μ hWeak hLRO
  let ρ := ProbabilityTheory.cond μ A
  letI : IsProbabilityMeasure ρ := cond_isProbabilityMeasure (ne_of_gt hApos)
  have hFields : ρ ∈ invariantFields (shiftGroup X V) := by
    refine mem_invariantFields_shiftGroup.mpr ⟨inferInstance, fun j => ?_⟩
    refine ⟨(shift V j).measurable_toFun, ?_⟩
    have heq : (shift V j).toFun = fun ω z => ω (z + -j) := by
      funext ω z
      rw [shift_toFun_apply, sub_eq_add_neg]
    rw [heq]
    exact hShift (-j)
  have hLaw : ρ ∈ laws :=
    mem_invariantG.mpr ⟨inferInstance, hGibbs ρ inferInstance hDLR, hFields.2⟩
  obtain ⟨F, C, hMono, hNonempty, hFol, hRegular, hFinite, _⟩ :=
    exists_monotone_regular_foelner_cube (ι := Fin d)
  obtain ⟨_, _, _, _, _, hDecomp, _⟩ :=
    ergodicDecomposition_invariantG_shiftGroup (γ := γ) hFol hMono hNonempty hRegular hFinite
      ⟨ρ, hLaw⟩
  obtain ⟨w, ⟨hwProb, hwSupp, hJoin⟩, _⟩ := hDecomp ρ hLaw
  letI : IsProbabilityMeasure w := hwProb
  let spin (ω : fssIVConfig d N) : ℝ := ω 0 k
  let f (ω : fssIVConfig d N) : ℝ≥0∞ := ENNReal.ofReal (spin ω + 1)
  have hSpin : Measurable spin :=
    measurable_subtypeVal.comp ((measurable_pi_apply k).comp (measurable_pi_apply 0))
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hSpin.add measurable_const)
  have hLInt (ν : Measure (fssIVConfig d N)) [IsProbabilityMeasure ν] :
      (∫⁻ ω, f ω ∂ν) = ENNReal.ofReal ((∫ ω, spin ω ∂ν) + 1) := by
    have hInt : Integrable spin ν := by
      refine Integrable.of_bound hSpin.aestronglyMeasurable 1 (ae_of_all ν fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact (ω 0 k).2
    have hPlus : Integrable (fun ω => spin ω + 1) ν := hInt.add (integrable_const 1)
    have hNonneg : 0 ≤ᵐ[ν] (fun ω => spin ω + 1) :=
      ae_of_all ν fun ω => by
        have hLower : -(1 : ℝ) ≤ spin ω := (ω 0 k).2.1
        exact neg_le_iff_add_nonneg.mp hLower
    change (∫⁻ ω, ENNReal.ofReal (spin ω + 1) ∂ν) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hPlus hNonneg,
      integral_add hInt (integrable_const 1)]
    simp
  refine ⟨γ, hKernel, ?_⟩
  by_contra hNone
  have hSupp : ∀ᵐ ν ∂w, ν ∈ laws.extremePoints ℝ≥0∞ := ae_iff.mpr hwSupp
  have hOne : ∀ᵐ ν ∂w, (∫⁻ ω, f ω ∂ν) = 1 := hSupp.mono fun ν hν => by
    letI : IsProbabilityMeasure ν := (mem_invariantG.mp (extremePoints_subset hν)).1
    have hz : (∫ ω, spin ω ∂ν) = 0 := by
      by_contra hne
      exact hNone ⟨ν, k, hν, hne⟩
    rw [hLInt ν, hz, zero_add, ENNReal.ofReal_one]
  have hAvg : (∫⁻ ω, f ω ∂ρ) = 1 := by
    rw [← hJoin, Measure.lintegral_join hf.aemeasurable, lintegral_congr_ae hOne]
    simp
  rw [hLInt ρ, ENNReal.ofReal_eq_one] at hAvg
  exact hMean (by change (∫ ω, spin ω ∂ρ) = 0; linarith)

end Coelestis.CriticalPhenomena
