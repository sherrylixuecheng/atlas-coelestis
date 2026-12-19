import LandauDamping.Book.Independent.Statement
import LandauDamping.Physical.ReconstructionInjective
import LandauDamping.Physical.CompetitorEquilibrium
import LandauDamping.Limit.EpsilonLimit.HkmClass.GevreyDomination
import LandauDamping.Limit.EquilibriumBridge.SchwartzGevrey

/-! # Independent finite equilibrium coefficients in the canonical source convention -/

namespace LandauDamping

open CylinderFourier Geometry MeasureTheory
open scoped ComplexConjugate ENNReal FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

namespace IndepMV

/-- A finite positive-radius analytic velocity coefficient belongs to unweighted `L²`. -/
theorem FiniteAnalyticCoeff.memLp {lam : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteAnalyticCoeff lam g) (hlam : 0 < lam) : MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm h.1]
  refine ⟨h.1.norm.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun eta => sq_nonneg ‖g eta‖)]
  refine lt_of_le_of_lt (lintegral_mono fun eta => ?_) (lt_top_iff_ne_top.mpr h.2)
  apply ENNReal.ofReal_le_ofReal
  have hw : 1 ≤ analyticWeight lam eta := by
    rw [analyticWeight]
    exact Real.one_le_exp (mul_nonneg hlam.le (norm_nonneg eta))
  have hn := norm_nonneg (g eta)
  exact pow_le_pow_left₀ hn (by nlinarith) 2

private theorem inverseAnalyticWeight_memLp (lam : ℝ) (hlam : 0 < lam) :
    MemLp (fun eta : EuclideanSpace ℝ (Fin d) => Real.exp (-lam * ‖eta‖)) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) => Real.exp (-lam * ‖eta‖)) volume := by
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ⟨hm.norm.pow 2, ?_⟩
  have hi := Background.integrable_exp_neg_mul_jbr (d := d) (lam0 := 2 * lam) (by positivity)
  refine HasFiniteIntegral.mono' ((hi.const_mul (Real.exp (2 * lam))).hasFiniteIntegral) ?_
  filter_upwards with eta
  have hn : ‖Real.exp (-lam * ‖eta‖)‖ = Real.exp (-lam * ‖eta‖) :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  rw [norm_pow, pow_two]
  simp only [hn]
  rw [← Real.exp_add]
  have hj := Limit.jbr_le_one_add_norm eta
  have he : -lam * ‖eta‖ + -lam * ‖eta‖ ≤ 2 * lam + -(2 * lam * jbr eta) := by
    nlinarith
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by simpa [mul_assoc] using he)


/-- The displayed analytic square is a Bochner-integrable real function. -/
theorem FiniteAnalyticCoeff.weightedSq_integrable {lam : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (h : FiniteAnalyticCoeff lam g) :
    Integrable (fun eta => (analyticWeight lam eta * ‖g eta‖) ^ 2) volume := by
  have hm : AEStronglyMeasurable
      (fun eta => (analyticWeight lam eta * ‖g eta‖) ^ 2) volume := by
    exact (by
      unfold analyticWeight
      fun_prop : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
        analyticWeight lam eta).aestronglyMeasurable.mul h.1.norm |>.pow 2
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun eta => sq_nonneg (analyticWeight lam eta * ‖g eta‖))]
  exact lt_top_iff_ne_top.mpr h.2
/-- A finite positive-radius analytic velocity coefficient is absolutely integrable. -/
theorem FiniteAnalyticCoeff.integrable {lam : ℝ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : FiniteAnalyticCoeff lam g) (hlam : 0 < lam) : Integrable g volume := by
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun eta => Real.exp (-lam * ‖eta‖)
  let B : EuclideanSpace ℝ (Fin d) → ℝ := fun eta => analyticWeight lam eta * ‖g eta‖
  have hBm : AEStronglyMeasurable B volume := by
    exact (by
      unfold analyticWeight
      fun_prop : Measurable fun eta : EuclideanSpace ℝ (Fin d) =>
        analyticWeight lam eta).aestronglyMeasurable.mul h.1.norm
  have hB2 : MemLp B 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hBm]
    refine ⟨hBm.norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun eta => sq_nonneg ‖B eta‖)]
    have heq : (fun eta => ENNReal.ofReal (‖B eta‖ ^ 2)) = fun eta =>
        ENNReal.ofReal ((analyticWeight lam eta * ‖g eta‖) ^ 2) := by
      funext eta
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (analyticWeight_pos lam eta).le (norm_nonneg _)
    rw [heq]
    exact lt_top_iff_ne_top.mpr h.2
  have hAB : Integrable (A * B) volume := by
    haveI : ENNReal.HolderTriple 2 2 1 :=
      ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
    exact memLp_one_iff_integrable.mp
      (MemLp.fun_mul (inverseAnalyticWeight_memLp lam hlam) hB2)
  refine ⟨h.1, ?_⟩
  refine hAB.hasFiniteIntegral.congr' (Filter.Eventually.of_forall fun eta => ?_)
  simp only [Pi.mul_apply, A, B, analyticWeight]
  have he : Real.exp (-lam * ‖eta‖) * Real.exp (lam * ‖eta‖) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  rw [← mul_assoc, he, one_mul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- An independently synthesized finite analytic velocity moment agrees almost everywhere with
the canonical coefficient of the dilated Schwartz equilibrium, up to the canonical degree sign. -/
theorem analyticMomentFamily_velocityDilate_ae_eq_of_isVelSynthesis
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (alpha : Fin d → ℕ) {lam : ℝ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (hsynth : IsVelSynthesis g
      (fun v => ((velMonomial alpha v : ℝ) : ℂ) * f0 v))
    (hfinite : FiniteAnalyticCoeff lam g) (hlam : 0 < lam) :
    (fun eta => Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0)
      alpha 0 eta) =ᵐ[volume]
      fun eta => (-1 : ℂ) ^ (∑ i, alpha i) * g eta := by
  let h : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    CylinderFourier.velMulCLM alpha f0
  let b : EuclideanSpace ℝ (Fin d) → ℂ :=
    (𝓕 (Limit.velocityDilate h) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
  have hbcont : Continuous b :=
    (𝓕 (Limit.velocityDilate h) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).continuous
  have hbint : Integrable b volume :=
    (𝓕 (Limit.velocityDilate h) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).integrable
  have hb2 : MemLp b 2 volume :=
    (𝓕 (Limit.velocityDilate h) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ).memLp
      2 (by norm_num) volume
  have hbsynth : ∀ v, Limit.velocitySynthesis b v =
      ((velMonomial alpha v : ℝ) : ℂ) * f0 v := by
    intro v
    calc
      Limit.velocitySynthesis b v = h v :=
        Limit.velocitySynthesis_fourier_velocityDilate h v
      _ = ((velMonomial alpha v : ℝ) : ℂ) * f0 v := by
        change CylinderFourier.velMulCLM alpha f0 v = _
        rw [CylinderFourier.velMulCLM_apply, IndepMV.velMonomial,
          CylinderFourier.velMonomial]
        push_cast
        rfl
  have hbg : b =ᵐ[volume] g :=
    Limit.velocitySynthesis_ae_eq_of_integrable_memLp hbint
      (hfinite.integrable hlam) hb2 (hfinite.memLp hlam) fun v => by
        rw [hbsynth v]
        exact hsynth v
  filter_upwards [hbg] with eta heta
  have hbval : b eta = Limit.velocityAnalysis
      (fun v => Limit.coordMonomial alpha v * f0 v) eta := by
    calc
      b eta = Limit.velocityAnalysis (h : EuclideanSpace ℝ (Fin d) → ℂ) eta :=
        congrFun (Limit.fourier_velocityDilate_eq_velocityAnalysis h) eta
      _ = Limit.velocityAnalysis (fun v => Limit.coordMonomial alpha v * f0 v) eta := by
        congr 2
        funext v
        change CylinderFourier.velMulCLM alpha f0 v = _
        rw [CylinderFourier.velMulCLM_apply,
          Limit.coordMonomial_eq_velMonomial]
  have hnu : ((PeriodicSynthesis.fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    Limit.fourierModeNormalization_ne_zero_complex d
  rw [Limit.analyticMomentFamilyOfSchwartz_velocityDilate_eq_physMomentCoeff,
    Limit.physMomentCoeff_const_position_zero, ← hbval, heta]
  field_simp [hnu]


/-- Finite independently synthesized analytic moments supply the canonical chart-side analytic
`L²` condition for the dilated equilibrium. -/
theorem analyticProfileL2_velocityDilate_of_isVelMomentSynthesisOn
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    {M : ℕ} {lam : ℝ}
    (hsynth : IsVelMomentSynthesisOn M g f0)
    (hfinite : ∀ alpha ∈ multiIdx d M, FiniteAnalyticCoeff lam (g alpha))
    (hlam : 0 < lam) :
    Limit.AnalyticProfileL2 M lam
      (Limit.schwartzProfile (Limit.velocityDilate f0)) := by
  intro alpha halpha
  have haIdx : alpha ∈ multiIdx d M := by
    simpa [mem_multiIdx] using halpha
  have hae := analyticMomentFamily_velocityDilate_ae_eq_of_isVelSynthesis f0 alpha
    (g alpha) (hsynth alpha haIdx) (hfinite alpha haIdx) hlam
  have hg := (hfinite alpha haIdx).weightedSq_integrable
  have hcoeff : Integrable (fun eta =>
      (Real.exp (lam * ‖eta‖) *
        ‖Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0) alpha 0 eta‖) ^ 2)
      volume := by
    refine hg.congr ?_
    filter_upwards [hae] with eta heta
    rw [heta, analyticWeight]
    simp
  have hemb : MeasurableEmbedding (FieldTrace.xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  have hchart := ((FieldTrace.xToEuclidean_measurePreserving d).integrable_comp_emb hemb).mpr hcoeff
  rw [Limit.analyticMomentFamilyOfSchwartz] at hchart
  refine hchart.congr (Filter.Eventually.of_forall fun zeta => ?_)
  change _ = (Real.exp (lam * ‖FieldTrace.xToEuclidean zeta‖) *
    ‖CoordSobolev.iteratedCoordDerivX alpha
      (Limit.schwartzProfile (Limit.velocityDilate f0)) zeta‖) ^ 2
  simp only [Function.comp_apply]
  rw [congrFun (Limit.momentFamilyOfProfile_zero_comp
    (Limit.schwartzProfile (Limit.velocityDilate f0)) alpha) zeta]
  simp


/-- The canonical physical moment sum is exactly the independently displayed finite analytic sum. -/
theorem physicalMomentSum_velocityDilate_eq_analyticVelNorm_sum
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (g : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    {M : ℕ} {lam : ℝ}
    (hsynth : IsVelMomentSynthesisOn M g f0)
    (hfinite : ∀ alpha ∈ multiIdx d M, FiniteAnalyticCoeff lam (g alpha))
    (hlam : 0 < lam) :
    Limit.physicalMomentSum M lam
        (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0)) =
      ∑ alpha ∈ multiIdx d M, analyticVelNorm lam (g alpha) := by
  have hset : multiIdx d M = MultiIndex.multiIndexLeDeg d M := by
    ext alpha
    simp [mem_multiIdx, MultiIndex.mem_multiIndexLeDeg]
  rw [hset]
  unfold Limit.physicalMomentSum analyticVelNorm
  apply Finset.sum_congr rfl
  intro alpha halpha
  congr 1
  apply integral_congr_ae
  have haIdx : alpha ∈ multiIdx d M := by
    rw [hset]
    exact halpha
  have hae := analyticMomentFamily_velocityDilate_ae_eq_of_isVelSynthesis f0 alpha
    (g alpha) (hsynth alpha haIdx) (hfinite alpha haIdx) hlam
  filter_upwards [hae] with eta heta
  rw [heta, analyticWeight]
  simp


private theorem velocityAnalysis_neg_eq_conj_of_real
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hreal : ∀ v, conj (f0 v) = f0 v)
    (eta : EuclideanSpace ℝ (Fin d)) :
    Limit.velocityAnalysis f0 (-eta) = conj (Limit.velocityAnalysis f0 eta) := by
  rw [Limit.velocityAnalysis_def, Limit.velocityAnalysis_def]
  calc
    (∫ v, f0 v * Complex.exp (-(Complex.I * ((⟪-eta, v⟫ : ℝ) : ℂ)))) =
        ∫ v, conj (f0 v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) ) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [map_mul, hreal, ← Complex.exp_conj]
      congr 2
      rw [inner_neg_left]
      push_cast
      simp
    _ = conj (∫ v, f0 v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) :=
      integral_conj

/-- A pointwise-real equilibrium has the canonical reflected-conjugate zero moment required by
source construction. -/
theorem analyticMomentFamily_velocityDilate_zero_conjRefl
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (hreal : ∀ v, conj (f0 v) = f0 v) :
    Limit.conjRefl
        (Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0) 0) =
      Limit.analyticMomentFamilyOfSchwartz (Limit.velocityDilate f0) 0 := by
  funext k eta
  by_cases hk : k = 0
  · subst k
    rw [Limit.conjRefl_apply, neg_zero]
    simp only [Limit.analyticMomentFamilyOfSchwartz,
      Limit.momentFamilyOfProfile_apply, Limit.zeroModeIndicator_zero]
    simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, one_mul]
    simp only [Complex.real_smul, Complex.ofReal_one, one_mul]
    change conj (CoordSobolev.iteratedCoordDerivX (fun _ => 0)
      (Limit.schwartzProfile (Limit.velocityDilate f0))
      (FieldTrace.euclideanToX (-eta))) =
        CoordSobolev.iteratedCoordDerivX (fun _ => 0)
          (Limit.schwartzProfile (Limit.velocityDilate f0))
          (FieldTrace.euclideanToX eta)
    rw [congrFun (CoordSobolev.iteratedCoordDerivX_zero
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
        (FieldTrace.euclideanToX (-eta)),
      congrFun (CoordSobolev.iteratedCoordDerivX_zero
      (Limit.schwartzProfile (Limit.velocityDilate f0)))
        (FieldTrace.euclideanToX eta)]
    rw [Limit.schwartzProfile_apply, Limit.schwartzProfile_apply,
      Limit.fourier_velocityDilate_eq_velocityAnalysis,
      FieldTrace.xToEuclidean_euclideanToX,
      FieldTrace.xToEuclidean_euclideanToX]
    simpa using (velocityAnalysis_neg_eq_conj_of_real f0 hreal (-eta)).symm
  · rw [Limit.conjRefl_apply,
      Limit.analyticMomentFamilyOfSchwartz,
      Limit.momentFamilyOfProfile_of_ne _ _ (neg_ne_zero.mpr hk) (-eta), map_zero,
      Limit.momentFamilyOfProfile_of_ne _ _ hk eta]

end IndepMV

end

end LandauDamping
