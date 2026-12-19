import LandauDamping.Limit.Existence.Barrier.EnergyDeriv
import LandauDamping.Limit.EpsilonLimit.Test
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction
import LandauDamping.Book.Independent.SourceReconstruction

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
  PeriodicSynthesis
open scoped ENNReal FourierTransform Topology

noncomputable section

variable {d : ℕ}

/-- A finite constant controlling the joint coefficient `L¹` norm by the Sobolev-multiplied
`L²` norm.  The harmless leading `1` makes strict positivity available without choosing a
distinguished coefficient point. -/
def sobolevL2ToL1Const (d : ℕ) (q0 : ℝ) : ℝ :=
  1 + (eLpNorm (fun p : CoeffIndex d d ↦ ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ)) 2
    (coeffMeasure d d)).toReal

theorem sobolevL2ToL1Const_pos (d : ℕ) (q0 : ℝ) :
    0 < sobolevL2ToL1Const d q0 := by
  unfold sobolevL2ToL1Const
  positivity

theorem sobolevL2ToL1Const_nonneg (d : ℕ) (q0 : ℝ) :
    0 ≤ sobolevL2ToL1Const d q0 := (sobolevL2ToL1Const_pos d q0).le

private theorem inverseSobolevWeight_memLp (q0 : ℝ) (hq0 : (d : ℝ) < q0) :
    MemLp (fun p : CoeffIndex d d ↦ mixedBracket p.1 p.2 ^ (-q0)) 2
      (coeffMeasure d d) := by
  have hm : AEStronglyMeasurable
      (fun p : CoeffIndex d d ↦ mixedBracket p.1 p.2 ^ (-q0))
      (coeffMeasure d d) :=
    (measurable_weight_uncurry (measurable_sobolevWeight (-q0))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := integrable_mixedBracket_rpow_neg_coeffMeasure (d := d) (q0 := q0) hq0
  convert hi using 1
  funext p
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mixedBracket_pos _ _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (mixedBracket_pos _ _).le]
  ring_nf

private theorem inverseSobolevWeightC_memLp (q0 : ℝ) (hq0 : (d : ℝ) < q0) :
    MemLp (fun p : CoeffIndex d d ↦ ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ)) 2
      (coeffMeasure d d) := by
  have hm : AEStronglyMeasurable
      (fun p : CoeffIndex d d ↦ ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ))
      (coeffMeasure d d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_weight_uncurry (measurable_sobolevWeight (-q0))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := integrable_mixedBracket_rpow_neg_coeffMeasure (d := d) (q0 := q0) hq0
  convert hi using 1
  funext p
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (mixedBracket_pos _ _) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (mixedBracket_pos _ _).le]
  ring_nf

theorem integrable_of_sobolevMulCoeff_memLp (q0 : ℝ) (hq0 : (d : ℝ) < q0)
    (a : MixedCoeffField d d)
    (hweighted : MemLp (mixedCoeffUncurry (sobolevMulCoeff q0 a)) 2
      (coeffMeasure d d)) :
    Integrable (mixedCoeffUncurry a) (coeffMeasure d d) := by
  have hp := MemLp.integrable_mul (inverseSobolevWeightC_memLp (d := d) q0 hq0) hweighted
  refine hp.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  change ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ) *
      (((mixedBracket p.1 p.2 ^ q0 : ℝ) : ℂ) * a p.1 p.2) = a p.1 p.2
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (mixedBracket_pos _ _),
    neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- Joint weighted Cauchy--Schwarz: `H^{q0}` coefficient control implies coefficient `L¹`
control whenever `q0 > d`. -/
theorem integral_norm_le_sobolevL2ToL1Const_mul (q0 : ℝ) (hq0 : (d : ℝ) < q0)
    (a : MixedCoeffField d d)
    (hweighted : MemLp (mixedCoeffUncurry (sobolevMulCoeff q0 a)) 2
      (coeffMeasure d d)) :
    ∫ p, ‖mixedCoeffUncurry a p‖ ∂coeffMeasure d d ≤
      sobolevL2ToL1Const d q0 *
        (eLpNorm (mixedCoeffUncurry (sobolevMulCoeff q0 a)) 2
          (coeffMeasure d d)).toReal := by
  have hw := inverseSobolevWeightC_memLp (d := d) q0 hq0
  have htwo : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hw' : MemLp (fun p : CoeffIndex d d ↦
      ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ)) (ENNReal.ofReal 2)
      (coeffMeasure d d) := by rw [htwo]; exact hw
  have hweighted' : MemLp (mixedCoeffUncurry (sobolevMulCoeff q0 a))
      (ENNReal.ofReal 2) (coeffMeasure d d) := by rw [htwo]; exact hweighted
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (E := ℂ) (f := fun p : CoeffIndex d d ↦ ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ))
    (g := mixedCoeffUncurry (sobolevMulCoeff q0 a))
    (p := 2) (q := 2) (μ := coeffMeasure d d) Real.HolderConjugate.two_two hw'
    hweighted'
  simp only [Real.rpow_two] at hCS
  have hid : ∀ p : CoeffIndex d d,
      ‖mixedCoeffUncurry a p‖ =
        ‖mixedBracket p.1 p.2 ^ (-q0)‖ *
          ‖mixedCoeffUncurry (sobolevMulCoeff q0 a) p‖ := by
    intro p
    change ‖a p.1 p.2‖ =
      ‖mixedBracket p.1 p.2 ^ (-q0)‖ *
        ‖((mixedBracket p.1 p.2 ^ q0 : ℝ) : ℂ) * a p.1 p.2‖
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (mixedBracket_pos _ _) _),
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (mixedBracket_pos _ _) _),
      ← mul_assoc, ← Real.rpow_add (mixedBracket_pos _ _), neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hid)]
  rw [integral_norm_sq_eq_eLpNorm_sq hw, integral_norm_sq_eq_eLpNorm_sq hweighted,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq ENNReal.toReal_nonneg] at hCS
  have hc : (eLpNorm (fun p : CoeffIndex d d ↦
      ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ)) 2
      (coeffMeasure d d)).toReal ≤ sobolevL2ToL1Const d q0 := by
    rw [sobolevL2ToL1Const]
    have hn : 0 ≤ (eLpNorm (fun p : CoeffIndex d d ↦
        ((mixedBracket p.1 p.2 ^ (-q0) : ℝ) : ℂ)) 2
        (coeffMeasure d d)).toReal := ENNReal.toReal_nonneg
    linarith
  simpa [Complex.norm_real] using
    hCS.trans (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg)

/-- Quantitative weighted `L²` convergence yields convergence to zero of the joint coefficient
`L¹` distance. -/
theorem tendsto_integral_norm_sub_of_tendsto_sobolevMulCoeff_Lp
    {I : Type*} {l : Filter I} [NeBot l] (q0 : ℝ) (hq0 : (d : ℝ) < q0)
    (a : I → MixedCoeffField d d) (b : MixedCoeffField d d)
    (hmem : ∀ i, MemLp
      (mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b))) 2 (coeffMeasure d d))
    (htend : Tendsto (fun i ↦
      (eLpNorm (mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b))) 2
        (coeffMeasure d d)).toReal) l (nhds 0)) :
    Tendsto (fun i ↦ ∫ p, ‖mixedCoeffUncurry (a i - b) p‖ ∂coeffMeasure d d)
      l (nhds 0) := by
  refine squeeze_zero' (g := fun i ↦ sobolevL2ToL1Const d q0 *
      (eLpNorm (mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b))) 2
        (coeffMeasure d d)).toReal)
    (Filter.Eventually.of_forall fun i ↦
    integral_nonneg fun _ ↦ norm_nonneg _) ?_ ?_
  · exact Filter.Eventually.of_forall fun i ↦
      integral_norm_le_sobolevL2ToL1Const_mul q0 hq0 (a i - b) (hmem i)
  · simpa using (tendsto_const_nhds.mul htend)

/-- Carrier-level formulation of the weighted `L²` to coefficient `L¹` convergence bridge. -/
theorem tendsto_integral_norm_sub_of_tendsto_CoeffL2
    {I : Type*} {l : Filter I} [NeBot l] (q0 : ℝ) (hq0 : (d : ℝ) < q0)
    (a : I → MixedCoeffField d d) (b : MixedCoeffField d d)
    (U : I → CoeffL2 d d) (V : CoeffL2 d d)
    (hU : ∀ i, (U i : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
      mixedCoeffUncurry (sobolevMulCoeff q0 (a i)))
    (hV : (V : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
      mixedCoeffUncurry (sobolevMulCoeff q0 b))
    (hlim : Tendsto U l (nhds V)) :
    Tendsto (fun i ↦ ∫ p, ‖mixedCoeffUncurry (a i - b) p‖ ∂coeffMeasure d d)
      l (nhds 0) := by
  have hae (i : I) : ((U i - V : CoeffL2 d d) : CoeffIndex d d → ℂ)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b)) := by
    filter_upwards [Lp.coeFn_sub (U i) V, hU i, hV] with p hsub hui hv
    rw [hsub, Pi.sub_apply, hui, hv, sobolevMulCoeff_sub]
    rfl
  have hmem (i : I) : MemLp
      (mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b))) 2 (coeffMeasure d d) := by
    have hm : AEStronglyMeasurable
        (mixedCoeffUncurry (sobolevMulCoeff q0 (a i - b))) (coeffMeasure d d) :=
      (Lp.aestronglyMeasurable (U i - V)).congr (hae i)
    exact (Lp.memLp (U i - V)).congr_norm hm
      ((hae i).mono fun _ hp ↦ congrArg norm hp)
  apply tendsto_integral_norm_sub_of_tendsto_sobolevMulCoeff_Lp q0 hq0 a b hmem
  have hn : Tendsto (fun i ↦ ‖U i - V‖) l (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  convert hn using 1
  funext i
  rw [Lp.norm_def, eLpNorm_congr_ae (hae i)]

/-- Absolute coefficient mass controls the reconstructed profile uniformly in position and
velocity, with the two normalization factors exposed. -/
theorem norm_profileReconstruction_le_coeffL1 (b : MixedCoeffField d d)
    (hb : Integrable (mixedCoeffUncurry b) (coeffMeasure d d))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ‖profileReconstruction b x v‖ ≤
      fourierModeNormalization d * velocitySynthesisNormalization d *
        ∫ p, ‖mixedCoeffUncurry b p‖ ∂coeffMeasure d d := by
  have hnorm : Integrable (fun p : CoeffIndex d d ↦ ‖b p.1 p.2‖)
      (coeffMeasure d d) := hb.norm
  rw [IndepMV.profileReconstruction_eq_source_sum hb]
  have hs : (∑' k : LatticeVec d, (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
      ∫ eta, b k eta * IndepMV.velChar eta v) * IndepMV.posChar k x) =
      (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
        IndepMV.mixedFourierIntegral b (xToEuclidean x, v)) := by
    rw [IndepMV.mixedFourierIntegral_eq_tsum hb.aestronglyMeasurable hnorm]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [xToEuclidean_eq_toEuclid, CoordSobolev.toEuclid_apply_coord]
    ring
  rw [hs]
  have hcn : ‖((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ)‖ =
      velocitySynthesisNormalization d := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ d : ℝ)⁻¹)]
    rfl
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fourierModeNormalization_nonneg d), hcn]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (fourierModeNormalization_nonneg d)
  refine mul_le_mul_of_nonneg_left ?_ (velocitySynthesisNormalization_nonneg d)
  unfold IndepMV.mixedFourierIntegral
  calc
    _ ≤ ∫ z, ‖IndepMV.mixedCoeffExtend b z‖
          ∂IndepMV.mixedFreqMeasure (d := d) :=
      VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞
        (IndepMV.mixedFreqMeasure (d := d))
        (IndepMV.sourceSynthesisPairing (d := d)).toLinearMap₁₂
        (IndepMV.mixedCoeffExtend b) (xToEuclidean x, v)
    _ = _ := by
      rw [IndepMV.mixedFreqMeasure,
        (IndepMV.measurableEmbedding_mixedFreqEmbed (d := d)).integral_map]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [IndepMV.mixedCoeffExtend_embed]
        rfl

/-- Joint coefficient `L¹` convergence gives pointwise convergence of the reconstructed
difference, uniformly through a bound independent of the evaluation point. -/
theorem profileReconstruction_sub_tendsto_zero_of_L1
    {I : Type*} {l : Filter I} [NeBot l]
    (a : I → MixedCoeffField d d) (b : MixedCoeffField d d)
    (hInt : ∀ i, Integrable (mixedCoeffUncurry (a i - b)) (coeffMeasure d d))
    (hL1 : Tendsto (fun i ↦
      ∫ p, ‖mixedCoeffUncurry (a i - b) p‖ ∂coeffMeasure d d) l (nhds 0))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ profileReconstruction (a i - b) x v) l (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (g := fun i ↦
      fourierModeNormalization d * velocitySynthesisNormalization d *
        ∫ p, ‖mixedCoeffUncurry (a i - b) p‖ ∂coeffMeasure d d)
    (Filter.Eventually.of_forall fun i ↦ norm_nonneg _) ?_ ?_
  · exact Filter.Eventually.of_forall fun i ↦
      norm_profileReconstruction_le_coeffL1 (a i - b) (hInt i) x v
  · simpa using ((tendsto_const_nhds.mul tendsto_const_nhds).mul hL1)

/-- Every retained regularized moment converges in joint coefficient `L¹` to its canonical raw
limit representative along the fixed positive scale sequence. -/
theorem EpsilonLimitSetup.regMoment_L1_tendsto {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) {alpha : Fin d → ℕ}
    (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Tendsto (fun n : ℕ ↦ ∫ p, ‖mixedCoeffUncurry
      ((D.S (positiveScaleSeq n)).a t alpha - D.limitMoment t alpha) p‖
        ∂coeffMeasure d d) atTop (nhds 0) := by
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  apply tendsto_integral_norm_sub_of_tendsto_CoeffL2 D.q0
    (D.C 1 one_pos).hq0.1
    (fun n ↦ (D.S (positiveScaleSeq n)).a t alpha) (D.limitMoment t alpha)
    (fun n ↦ regXlowPoint P D.S D.C t t.property (positiveScaleSeq n) idx)
    ((D.limitCurve t) idx)
  · intro n
    exact coeFn_regXlowPoint_apply D.S D.C t.property (positiveScaleSeq_pos n) idx
  · exact Filter.Eventually.of_forall fun p ↦ by
      rw [D.limitMoment_of_mem t halpha]
      exact (congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0 (D.limitCurve t) idx) p).symm
  · exact (D.regMomentLp_tendsto t halpha).comp positiveScaleSeq_tendsto

/-- The reconstructed difference of every retained moment converges pointwise to zero.  The
estimate is uniform in the evaluation point. -/
theorem EpsilonLimitSetup.regMoment_profileReconstruction_sub_tendsto_zero
    {P : LDParameters d} (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T)
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (x : X d) (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ profileReconstruction
      ((D.S (positiveScaleSeq n)).a t alpha - D.limitMoment t alpha) x v)
      atTop (nhds 0) := by
  let idx : RetainedIndex P := ⟨alpha, halpha⟩
  apply profileReconstruction_sub_tendsto_zero_of_L1
    (fun n ↦ (D.S (positiveScaleSeq n)).a t alpha) (D.limitMoment t alpha)
  · intro n
    let U : CoeffL2 d d :=
      regXlowPoint P D.S D.C t t.property (positiveScaleSeq n) idx
    let V : CoeffL2 d d := (D.limitCurve t) idx
    have hU : (U : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S (positiveScaleSeq n)).a t alpha)) :=
      coeFn_regXlowPoint_apply D.S D.C t.property (positiveScaleSeq_pos n) idx
    have hV : (V : CoeffIndex d d → ℂ) =ᵐ[coeffMeasure d d]
        mixedCoeffUncurry (sobolevMulCoeff D.q0 (D.limitMoment t alpha)) :=
      Filter.Eventually.of_forall fun p ↦ by
        rw [D.limitMoment_of_mem t halpha]
        exact (congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0 (D.limitCurve t) idx) p).symm
    have hae : ((U - V : CoeffL2 d d) : CoeffIndex d d → ℂ)
        =ᵐ[coeffMeasure d d] mixedCoeffUncurry (sobolevMulCoeff D.q0
          ((D.S (positiveScaleSeq n)).a t alpha - D.limitMoment t alpha)) := by
      filter_upwards [Lp.coeFn_sub U V, hU, hV] with p hsub hu hv
      rw [hsub, Pi.sub_apply, hu, hv, sobolevMulCoeff_sub]
      rfl
    have hm : AEStronglyMeasurable (mixedCoeffUncurry (sobolevMulCoeff D.q0
        ((D.S (positiveScaleSeq n)).a t alpha - D.limitMoment t alpha)))
        (coeffMeasure d d) := (Lp.aestronglyMeasurable (U - V)).congr hae
    have hmem : MemLp (mixedCoeffUncurry (sobolevMulCoeff D.q0
        ((D.S (positiveScaleSeq n)).a t alpha - D.limitMoment t alpha))) 2
        (coeffMeasure d d) :=
      (Lp.memLp (U - V)).congr_norm hm (hae.mono fun _ hp ↦ congrArg norm hp)
    exact integrable_of_sobolevMulCoeff_memLp D.q0 (D.C 1 one_pos).hq0.1 _ hmem
  · exact D.regMoment_L1_tendsto t halpha

end

end Limit

end LandauDamping
