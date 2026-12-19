import LandauDamping.Book.Independent.FiniteSynthesisSobolev
import LandauDamping.Book.Independent.SourceReconstruction
import LandauDamping.Book.Independent.PhysicalClassSub

/-!
# Sobolev continuity of finite Gevrey synthesis

Weighted mixed coefficient convergence is transferred first to every fixed evaluation of every
physical derivative and then, by a finite-basis argument, to the full multilinear derivative.
-/

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory Filter Limit
open scoped ContDiff ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Finite weighted Gevrey square integrability is closed under coefficient subtraction. -/
theorem FiniteGevreyCoeff.sub {lam s : ℝ}
    {a b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : FiniteGevreyCoeff lam s a) (hb : FiniteGevreyCoeff lam s b) :
    FiniteGevreyCoeff lam s (a - b) := by
  let W : CoeffIndex d d → ℂ := fun p =>
    (gevWeight lam s p.1 p.2 : ℂ)
  have hW : Measurable W := by
    apply Complex.measurable_ofReal.comp
    refine measurable_weight_uncurry (W := fun k eta => gevWeight lam s k eta) ?_
    intro k
    have hbr (eta : EuclideanSpace ℝ (Fin d)) :
        bracket k eta = mixedBracket k eta := by
      simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]
    simp only [gevWeight, hbr]
    exact Real.measurable_exp.comp ((measurable_sobolevWeight s k).const_mul lam)
  have weighted_mem (c) (hc : FiniteGevreyCoeff lam s c) :
      MemLp (fun p : CoeffIndex d d => W p * c p.1 p.2) 2
        (Measure.count.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : CoeffIndex d d => W p * c p.1 p.2)
        (Measure.count.prod volume) := hW.aestronglyMeasurable.mul hc.1
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ⟨hm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun p => sq_nonneg ‖W p * c p.1 p.2‖)]
    have heq : (fun p : CoeffIndex d d =>
        ENNReal.ofReal (‖W p * c p.1 p.2‖ ^ 2)) = fun p =>
        ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖c p.1 p.2‖) ^ 2) := by
      funext p
      simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gevWeight_pos _ _ _ _).le]
    rw [heq]
    exact lt_top_iff_ne_top.mpr hc.2
  have hmem := (weighted_mem a ha).sub (weighted_mem b hb)
  have heq : (fun p : CoeffIndex d d => W p * a p.1 p.2) -
      (fun p : CoeffIndex d d => W p * b p.1 p.2) =
      fun p => W p * (a - b) p.1 p.2 := by
    funext p
    simp only [Pi.sub_apply]
    ring
  rw [heq] at hmem
  refine ⟨ha.1.sub hb.1, ?_⟩
  have hm : AEStronglyMeasurable (fun p : CoeffIndex d d => W p * (a - b) p.1 p.2)
      (Measure.count.prod volume) := hW.aestronglyMeasurable.mul (ha.1.sub hb.1)
  rw [memLp_two_iff_integrable_sq_norm hm] at hmem
  have hInt := hmem.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun p => sq_nonneg ‖W p * (a - b) p.1 p.2‖)] at hInt
  have htop : (∫⁻ p, ENNReal.ofReal (‖W p * (a - b) p.1 p.2‖ ^ 2)
      ∂(Measure.count.prod volume)) ≠ ⊤ := hInt.ne
  have heqInt : (fun p : CoeffIndex d d => ENNReal.ofReal
      ((gevWeight lam s p.1 p.2 * ‖(a - b) p.1 p.2‖) ^ 2)) =
      fun p => ENNReal.ofReal (‖W p * (a - b) p.1 p.2‖ ^ 2) := by
    funext p
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gevWeight_pos _ _ _ _).le]
  rw [heqInt]
  exact htop

/-- Normalized finite Gevrey synthesis is linear under coefficient subtraction. -/
theorem synth_sub_of_finiteGevreyCoeff {lam s : ℝ}
    {a b : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : FiniteGevreyCoeff lam s a) (hb : FiniteGevreyCoeff lam s b)
    (hlam : 0 < lam) (hs : 0 < s) (x : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    synth (a - b) x v = synth a x v - synth b x v := by
  have haInt := ha.integrable hlam hs
  have hbInt := hb.integrable hlam hs
  have hrecon (c) (hc : Integrable (Function.uncurry c) (coeffMeasure d d)) :
      synth c x v = (PeriodicSynthesis.fourierModeNormalization d : ℂ)⁻¹ *
        Limit.profileReconstruction c x v := by
    rw [profileReconstruction_eq_source_sum hc]
    have hnu : (PeriodicSynthesis.fourierModeNormalization d : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < PeriodicSynthesis.fourierModeNormalization d by
        unfold PeriodicSynthesis.fourierModeNormalization
        positivity).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hnu, one_mul]
    unfold synth
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  rw [hrecon (a - b) (haInt.sub hbInt), hrecon a haInt, hrecon b hbInt,
    Limit.profileReconstruction_sub_of_integrable a b haInt hbInt]
  ring

/-- A Gevrey coefficient family converging to zero synthesizes derivatives converging to zero in
physical `L²`, after evaluation on any fixed physical directions. -/
theorem tendsto_eLpNorm_iteratedFDeriv_synth_apply
    {I : Type*} {l : Filter I} [l.NeBot] {n : ℕ} {lam s : ℝ}
    (b : I → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hfin : ∀ i, FiniteGevreyCoeff lam s (b i)) (hlam : 0 < lam) (hs : 0 < s)
    (ht : Tendsto (fun i =>
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) *
        ‖b i k eta‖ₑ)).toReal) l (nhds 0))
    (w : Fin n → PhysicalPhaseSpace d) :
    Tendsto (fun i => (eLpNorm (fun p : PhysicalPhaseSpace d =>
      iteratedFDeriv ℝ n (Function.uncurry (synth (b i))) p w) 2
        (physicalMeasure d)).toReal) l (nhds 0) := by
  let T := physicalPhaseToEuclidean d
  let wE : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun j => T (w j)
  let c : I → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun i => fixedDirectionDerivCoeff (b i) wE
  let q : I → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ := fun i x v =>
    iteratedFDeriv ℝ n
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        synth (b i) (fun j => z.1 j) z.2) (xToEuclidean x, v) wE
  have hcfin : ∀ i, FiniteGevreyCoeff (lam / 2) s (c i) := fun i =>
    (hfin i).fixedDirectionDerivCoeff hlam hs wE
  have hcsynth : ∀ i, IsMixedSynthesis (c i) (q i) := fun i =>
    isMixedSynthesis_iteratedFDeriv_synth_fixedDirections (hfin i) hlam hs wE
  have hct : Tendsto (fun i =>
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight (lam / 2) s k eta) *
        ‖c i k eta‖ₑ)).toReal) l (nhds 0) := by
    exact tendsto_ennMixedL2_fixedDirectionDerivCoeff b hlam hs hfin wE ht
  have hscalar := tendsto_toReal_eLpNorm_synthesis_of_tendsto_gevrey
    (lam := lam / 2) (s := s) (b := c) (q := q) (by positivity) hs hcfin hcsynth hct
  apply hscalar.congr'
  exact Eventually.of_forall fun i => by
    have heq : (fun p : PhysicalPhaseSpace d =>
        iteratedFDeriv ℝ n (Function.uncurry (synth (b i))) p w) =
        Function.uncurry (q i) := by
      funext p
      let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℂ := fun z =>
        synth (b i) (fun j => z.1 j) z.2
      have hF : ContDiff ℝ ∞ F := by
        let c₀ : ℂ := ((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)
        have hpoly : ∀ r : ℕ, Integrable (fun p : CoeffIndex d d =>
            mixedBracket p.1 p.2 ^ (r : ℝ) * ‖b i p.1 p.2‖) (coeffMeasure d d) :=
          fun r => (hfin i).integrable_poly_mul hlam hs r
        have hmom : ∀ r : ℕ, Integrable (fun z => ‖z‖ ^ r * ‖mixedCoeffExtend (b i) z‖)
            (mixedFreqMeasure (d := d)) := fun r =>
          integrable_mixedCoeffExtend_moment r (hfin i).1 (hpoly r)
        have hfourier : ContDiff ℝ ∞ (mixedFourierIntegral (b i)) :=
          VectorFourier.contDiff_fourierIntegral (L := sourceSynthesisPairing (d := d))
            (fun r _ => hmom r)
        have hnorm : Integrable (fun p : CoeffIndex d d => ‖b i p.1 p.2‖)
            (coeffMeasure d d) := by simpa using hpoly 0
        have hrecon : F = fun z => c₀ * mixedFourierIntegral (b i) z := by
          funext z
          rw [mixedFourierIntegral_eq_tsum (hfin i).1 hnorm z.1 z.2]
          rfl
        rw [hrecon]
        exact contDiff_const.mul hfourier
      have hfun : Function.uncurry (synth (b i)) = F ∘ T := by funext z; rfl
      rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right T hF p
        (by exact_mod_cast le_top)]
      rfl
    change (eLpNorm (Function.uncurry (q i)) 2 (Limit.physProdMeasure d)).toReal =
      (eLpNorm (fun p : PhysicalPhaseSpace d =>
        iteratedFDeriv ℝ n (Function.uncurry (synth (b i))) p w) 2
          (physicalMeasure d)).toReal
    rw [← heq]
    rfl

set_option synthInstance.maxHeartbeats 100000 in
-- The finite-basis theorem performs a bounded finite recursion over derivative directions.
/-- Full multilinear physical derivatives converge in `L²` whenever the coefficients converge in
the common positive-radius Gevrey norm. -/
theorem tendsto_eLpNorm_iteratedFDeriv_synth
    {I : Type*} {l : Filter I} [l.NeBot] {n : ℕ} {lam s : ℝ}
    (b : I → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hfin : ∀ i, FiniteGevreyCoeff lam s (b i)) (hlam : 0 < lam) (hs : 0 < s)
    (ht : Tendsto (fun i =>
      (ennMixedL2 (fun k eta => ENNReal.ofReal (gevWeight lam s k eta) *
        ‖b i k eta‖ₑ)).toReal) l (nhds 0)) :
    Tendsto (fun i => (eLpNorm
      (iteratedFDeriv ℝ n (Function.uncurry (synth (b i)))) 2
        (physicalMeasure d)).toReal) l (nhds 0) := by
  apply ContinuousMultilinearMap.tendsto_eLpNorm_zero_of_forall_eval
    (physicalPhaseBasis d) n
  · intro i w
    exact memLp_iteratedFDeriv_synth_apply (hfin i) hlam hs w
  · intro w
    exact tendsto_eLpNorm_iteratedFDeriv_synth_apply b hfin hlam hs ht w

/-- Common-radius Gevrey convergence of every retained moment coefficient gives continuity in the
finite physical `H^K_L` distance. -/
theorem continuousPhysicalHkEllOn_synth {K L : ℕ} {lam s : ℝ}
    (I : Set ℝ)
    (a : ℝ → (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hsynth : ∀ t ∈ I, IsMomentSynthesisOn L (a t) (synth (a t 0)))
    (hfin : ∀ t, ∀ alpha ∈ multiIdx d L, FiniteGevreyCoeff lam s (a t alpha))
    (hlam : 0 < lam) (hs : 0 < s)
    (hconv : ∀ t ∈ I, ∀ alpha ∈ multiIdx d L,
      Tendsto (fun tau => (ennMixedL2 (fun k eta =>
        ENNReal.ofReal (gevWeight lam s k eta) *
          ‖(a tau alpha - a t alpha) k eta‖ₑ)).toReal)
        (nhdsWithin t I) (nhds 0)) :
    ContinuousPhysicalHkEllOn K L (fun t => synth (a t 0)) I := by
  classical
  have hmem : ∀ t ∈ I, MemPhysicalHkEll K L (synth (a t 0)) := fun t ht =>
    memPhysicalHkEll_synth_of_momentSynthesisOn (a t) (hsynth t ht) (hfin t) hlam hs
  refine ⟨hmem, ?_⟩
  intro t ht
  letI : (nhdsWithin t I).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure ht)
  unfold physicalHkEllDistance
  have hterm (alpha : Fin d → ℕ) (halpha : alpha ∈ multiIdx d L)
      (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
      Tendsto (fun tau => (eLpNorm
        (iteratedFDeriv ℝ j (physicalMoment alpha (synth (a tau 0))) -
          iteratedFDeriv ℝ j (physicalMoment alpha (synth (a t 0))))
        2 (physicalMeasure d)).toReal) (nhdsWithin t I) (nhds 0) := by
        have hmoment (tau : ℝ) (htau : tau ∈ I) :
            physicalMoment alpha (fun x v => synth (a tau 0) x v - synth (a t 0) x v) =
              Function.uncurry (synth (a tau alpha - a t alpha)) := by
          rw [physicalMoment_sub,
            physicalMoment_eq_uncurry_synth_of_isMixedSynthesis alpha _ _
              (hsynth tau htau alpha halpha),
            physicalMoment_eq_uncurry_synth_of_isMixedSynthesis alpha _ _
              (hsynth t ht alpha halpha)]
          funext p
          exact (synth_sub_of_finiteGevreyCoeff (hfin tau alpha halpha)
            (hfin t alpha halpha) hlam hs p.1 p.2).symm
        have hder := tendsto_eLpNorm_iteratedFDeriv_synth (n := j)
          (fun tau => a tau alpha - a t alpha)
          (fun tau => (hfin tau alpha halpha).sub (hfin t alpha halpha))
          hlam hs (hconv t ht alpha halpha)
        apply hder.congr'
        filter_upwards [self_mem_nhdsWithin] with tau htau
        rw [← hmoment tau htau,
          iteratedFDeriv_physicalMoment_sub (hmem tau htau) (hmem t ht)
            (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
  have halpha (alpha : Fin d → ℕ) (halpha : alpha ∈ multiIdx d L) :
      Tendsto (fun tau => ∑ j ∈ Finset.range (K + 1),
        (eLpNorm
          (iteratedFDeriv ℝ j (physicalMoment alpha (synth (a tau 0))) -
            iteratedFDeriv ℝ j (physicalMoment alpha (synth (a t 0))))
          2 (physicalMeasure d)).toReal) (nhdsWithin t I) (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (K + 1)) (hterm alpha halpha)
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (multiIdx d L) halpha

end

end LandauDamping.IndepMV
