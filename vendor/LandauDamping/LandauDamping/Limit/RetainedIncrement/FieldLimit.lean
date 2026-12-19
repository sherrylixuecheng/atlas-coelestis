import LandauDamping.Limit.RetainedIncrement.Norm
import LandauDamping.Limit.WeightedScattering.PuncturedField
import LandauDamping.Limit.EpsilonLimit.PointwiseUniform
import LandauDamping.Limit.EpsilonLimit.Test
import LandauDamping.Limit.Existence.Barrier.L2Class
import LandauDamping.Limit.RetainedIncrement.Regularized
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.CLM

/-! # Bundle-free coefficient field decay for retained increments

The field trace uses the continuous zeroth representative. No top-moment representative is
evaluated on the moving trace. Elaboration is deferred under the user's no-build instruction.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- `ℝ → ℂ` is a distance-preserving embedding.  Mathlib has no lemma under this name, and the
two-line `simp` normal form is used at three places below. -/
theorem dist_complex_ofReal (x y : ℝ) : dist ((x : ℂ)) ((y : ℂ)) = dist x y := by
  simp [Complex.dist_eq, Real.dist_eq, ← Complex.ofReal_sub]

/-! ## The three regularized field-mass lemmas moved to `Regularized.lean`

`Limit.EpsilonLimitSetup.regField_measurable`,
`Limit.EpsilonLimitSetup.regRetainedFieldMass_measurable` and
`Limit.EpsilonLimitSetup.integrableOn_regRetainedFieldMass` used to stand here.  They are
consumed by `Limit.EpsilonLimitEquationSetup.reg_increment_le`, which lives one file **upstream**
in `RetainedIncrement/Regularized.lean`, so as written the subtree could not compile at all.
They moved there unchanged; they only ever used
`Limit.EpsilonLimitSetup.regMoment_joint_measurable`, which is declared at the top of that same
file. -/

/-- Uniform convergence of the actual coefficient field mass on a fixed horizon.
The horizon-dependent dominating constant is used only for convergence. -/
theorem EpsilonLimitSetup.tendstoUniformlyOn_retainedFieldMass {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    TendstoUniformlyOn
      (fun eps t => retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a t 0) t))
      (fun t => retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep t) t))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (Set.Icc (0 : ℝ) D.T) := by
  classical
  let u : LatticeVec d → ℝ := fun k =>
    bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0)
  have hu : Summable u :=
    (summable_latticeBracket_rpow_neg_of_lt (D.C 1 zero_lt_one).hq0.1).mul_left _
  have hcomponent : ∀ j : Fin d, TendstoUniformlyOn
      (fun eps t => ∑' k : LatticeVec d,
        (‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖ : ℂ))
      (fun t => ∑' k : LatticeVec d,
        (‖bareFieldCoeff D.W (D.limitCoeffRep t) t k j‖ : ℂ))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (Set.Icc (0 : ℝ) D.T) := by
    intro j
    apply tendstoUniformlyOn_tsum_of_dominated hu
    · filter_upwards [self_mem_nhdsWithin] with eps heps t ht k
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using
        D.norm_fieldCoeff_reg_le heps ht k j
    · intro t ht k
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using
        D.norm_bareFieldCoeff_limit_le ht k j
    · intro k
      have h := D.tendstoUniformlyOn_fieldCoeff k j
      rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro delta hdelta
      filter_upwards [h delta hdelta] with eps heps t ht
      rw [dist_complex_ofReal]
      refine (dist_norm_norm_le _ _).trans_lt ?_
      rw [← dist_eq_norm]
      exact heps t ht
  have hsum := tendstoUniformlyOn_finset_sum Finset.univ (fun j _ => hcomponent j)
  rw [Metric.tendstoUniformlyOn_iff] at hsum ⊢
  intro delta hdelta
  filter_upwards [hsum delta hdelta] with eps heps t ht
  have h := heps t ht
  simpa only [← Complex.ofReal_tsum, ← Complex.ofReal_sum, dist_complex_ofReal,
    retainedFieldMass] using h

/-- The limiting coefficient field mass is measurable on the horizon. -/
theorem EpsilonLimitSetup.retainedFieldMass_measurable {P : LDParameters d}
    (D : EpsilonLimitSetup P) :
    Measurable (fun t : Set.Icc (0 : ℝ) D.T =>
      retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep t) t)) := by
  apply measurable_of_tendsto_metrizable
    (fun n : ℕ => D.regRetainedFieldMass_measurable (positiveScaleSeq_pos n))
  apply tendsto_pi_nhds.mpr
  intro t
  exact (D.tendstoUniformlyOn_retainedFieldMass.tendsto_at t.property).comp
    positiveScaleSeq_tendsto

/-- The limiting weighted field mass is integrable on every forward subinterval. -/
theorem EpsilonLimitSetup.integrableOn_retainedFieldMass {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t t' : ℝ)
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.T) :
    IntegrableOn (fun tau => (1 + tau) *
      retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau)) (Set.Ioc t t') := by
  classical
  let u : LatticeVec d → ℝ := fun k =>
    bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0)
  have hu : Summable u :=
    (summable_latticeBracket_rpow_neg_of_lt (D.C 1 zero_lt_one).hq0.1).mul_left _
  let B : ℝ := (1 + |D.T|) * |(d : ℝ) * ∑' k, u k|
  have hmass : ∀ tau ∈ Set.Icc (0 : ℝ) D.T,
      retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau) ≤
        |(d : ℝ) * ∑' k, u k| := by
    intro tau htau
    have hj : ∀ j : Fin d,
        (∑' k, ‖bareFieldCoeff D.W (D.limitCoeffRep tau) tau k j‖) ≤ ∑' k, u k := by
      intro j
      have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => D.norm_bareFieldCoeff_limit_le htau k j) hu
      exact Summable.tsum_le_tsum (fun k => D.norm_bareFieldCoeff_limit_le htau k j) hs hu
    calc
      retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau) ≤
          ∑ _j : Fin d, ∑' k, u k := Finset.sum_le_sum fun j _ => hj j
      _ = (d : ℝ) * ∑' k, u k := by simp
      _ ≤ _ := le_abs_self _
  have hm : Measurable (fun tau : Set.Icc (0 : ℝ) D.T =>
      (1 + (tau : ℝ)) * retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau)) :=
    (measurable_const.add measurable_subtype_coe).mul D.retainedFieldMass_measurable
  obtain ⟨f, hf, hfeq⟩ :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).exists_measurable_extend hm
      (fun _ => inferInstance)
  have hae : f =ᵐ[volume.restrict (Set.Ioc t t')]
      (fun tau => (1 + tau) * retainedFieldMass
        (bareFieldCoeff D.W (D.limitCoeffRep tau) tau)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
    exact congrFun hfeq (⟨tau, ⟨ht.trans htau.1.le, htau.2.trans htT⟩⟩ :
      Set.Icc (0 : ℝ) D.T)
  have hc : Integrable (fun _ : ℝ => B) (volume.restrict (Set.Ioc t t')) := integrable_const B
  apply hc.mono' (hf.aestronglyMeasurable.restrict.congr hae)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
  have htau0 : 0 ≤ tau := ht.trans htau.1.le
  have htauT : tau ≤ D.T := htau.2.trans htT
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (by linarith) (retainedFieldMass_nonneg _))]
  exact mul_le_mul (show 1 + tau ≤ 1 + |D.T| by linarith [le_abs_self D.T])
    (hmass tau ⟨htau0, htauT⟩) (retainedFieldMass_nonneg _) (by positivity)

/-- The scalar field-mass integrals converge on each fixed forward subinterval. -/
theorem EpsilonLimitSetup.tendsto_integral_retainedFieldMass {P : LDParameters d}
    (D : EpsilonLimitSetup P) {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.T) :
    Tendsto (fun eps => ∫ tau in Set.Ioc t t', (1 + tau) *
      retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (∫ tau in Set.Ioc t t', (1 + tau) *
        retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau))) := by
  let bound : ℝ → ℝ := fun tau =>
    (1 + tau) * retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau) +
      (1 + |D.T|)
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (D.integrableOn_regRetainedFieldMass heps t t' ht htt htT).aestronglyMeasurable
  · have hclose := (Metric.tendstoUniformlyOn_iff.mp
      D.tendstoUniformlyOn_retainedFieldMass) 1 zero_lt_one
    filter_upwards [hclose] with eps heps
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
    have htau0 : 0 ≤ tau := ht.trans htau.1.le
    have htauT : tau ≤ D.T := htau.2.trans htT
    have hdist := heps tau ⟨htau0, htauT⟩
    have hdiff :
        retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau) -
          retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau) < 1 := by
      have h := (abs_sub_lt_iff.mp (show
          |retainedFieldMass (bareFieldCoeff D.W (D.limitCoeffRep tau) tau) -
            retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau)| < 1 by
          simpa only [Real.dist_eq] using hdist)).2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff.le (show 0 ≤ 1 + tau by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by linarith) (retainedFieldMass_nonneg _))]
    dsimp [bound]
    nlinarith [le_abs_self D.T]
  · exact (D.integrableOn_retainedFieldMass t t' ht htt htT).add (integrable_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
    exact (D.tendstoUniformlyOn_retainedFieldMass.tendsto_at
      ⟨ht.trans htau.1.le, htau.2.trans htT⟩).const_mul (1 + tau)

/-! ## The bounded inverse-Sobolev bridge -/

/-- Apply the existing bounded reciprocal multiplier to a coefficient `L²` class.  The two
Fourier isometries only transport the multiplier from `CylinderL2` back to `CoeffL2`. -/
noncomputable def sobolevUnweightCoeff (q : ℝ) (hq : 0 ≤ q) (u : CoeffL2 d d) : CoeffL2 d d :=
  Fcyl d d (gevreyInvCLM (d := d) (n := d) hq le_rfl 1 ((Fcyl d d).symm u))

/-- The reciprocal multiplier is continuous on coefficient `L²`. -/
theorem continuous_sobolevUnweightCoeff (q : ℝ) (hq : 0 ≤ q) :
    Continuous (sobolevUnweightCoeff (d := d) q hq) := by
  exact (Fcyl d d).continuous.comp
    ((gevreyInvCLM (d := d) (n := d) hq le_rfl 1).continuous.comp (Fcyl d d).symm.continuous)

/-- On a finite `H^q` representative, the bounded reciprocal multiplier recovers its raw
unweighted `L²` class.  This is the representative identification needed before taking norms. -/
theorem sobolevUnweightCoeff_toLp (q : ℝ) (hq : 0 ≤ q) (a : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    sobolevUnweightCoeff (d := d) q hq
        ((memLp_two_sobolevMulCoeff q hmeas hfin).toLp
          (mixedCoeffUncurry (sobolevMulCoeff q a))) =
      (memLp_two_of_weightedCoeffSq_zero_ne_top hmeas
        (weightedCoeffSq_ne_top_of_exponent_le hq _ hfin)).toLp (mixedCoeffUncurry a) := by
  let U := (memLp_two_sobolevMulCoeff q hmeas hfin).toLp
    (mixedCoeffUncurry (sobolevMulCoeff q a))
  let hzero := memLp_two_of_weightedCoeffSq_zero_ne_top hmeas
    (weightedCoeffSq_ne_top_of_exponent_le hq _ hfin)
  let V := hzero.toLp (mixedCoeffUncurry a)
  change Fcyl d d (gevreyInvCLM (d := d) (n := d) hq le_rfl 1 ((Fcyl d d).symm U)) = V
  apply Lp.ext
  have hr := realizes_gevreyInvCLM (d := d) (n := d) hq le_rfl 1 ((Fcyl d d).symm U)
  rw [realizes_iff] at hr
  filter_upwards [hr, (memLp_two_sobolevMulCoeff q hmeas hfin).coeFn_toLp,
    hzero.coeFn_toLp] with p hp hU hV
  rw [hp, formalCoeff_apply, LinearIsometryEquiv.apply_symm_apply, hU, hV,
    gevreyInvSymbol_apply, sobolevGevreyWeight_lam_zero, mixedCoeffUncurry_apply,
    sobolevMulCoeff_apply]
  rw [← sobolevWeight_apply, Complex.ofReal_inv,
    inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (sobolevWeight_pos q p.1 p.2)))]
  rfl

theorem sobolevUnweightCoeff_sub (q : ℝ) (hq : 0 ≤ q) (u v : CoeffL2 d d) :
    sobolevUnweightCoeff (d := d) q hq (u - v) =
      sobolevUnweightCoeff (d := d) q hq u - sobolevUnweightCoeff (d := d) q hq v := by
  simp [sobolevUnweightCoeff]

set_option maxHeartbeats 1600000 in
-- The `Lp`/`LinearIsometryEquiv` layer makes the two coordinate identifications below exceed
-- the default budget; the proof is a chain of rewrites, not a search.
/-- The retained unweighted endpoint increment norm converges to the corresponding norm of the
canonical limit representatives.  Only the contraction from `H^{q0}` to `L²` is used. -/
theorem EpsilonLimitSetup.tendsto_xscatNorm_increment {P : LDParameters d}
    (D : EpsilonLimitSetup P) {N : ℕ} (hN : N ≤ Nat.floor P.m)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) D.T) (ht' : t' ∈ Set.Icc (0 : ℝ) D.T) :
    Tendsto (fun eps => xscatNorm N (fun alpha =>
      mixedCoeffUncurry ((D.S eps).a t' alpha) -
        mixedCoeffUncurry ((D.S eps).a t alpha)))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (xscatNorm N (fun alpha => mixedCoeffUncurry (D.limitMomentReal t' alpha) -
        mixedCoeffUncurry (D.limitMomentReal t alpha)))) := by
  classical
  have hsub : multiIndexLeDeg d N ⊆ multiIndexLeDeg d (Nat.floor P.m) :=
    fun alpha ha => mem_multiIndexLeDeg.mpr ((mem_multiIndexLeDeg.mp ha).trans hN)
  have hcoord : ∀ alpha ∈ multiIndexLeDeg d N,
      Tendsto (fun eps => sobolevNormQ 0
        (mixedCoeffUncurry ((D.S eps).a t' alpha) -
          mixedCoeffUncurry ((D.S eps).a t alpha)))
        (𝓝[Set.Ioi (0 : ℝ)] 0)
        (𝓝 (sobolevNormQ 0 (mixedCoeffUncurry (D.limitMomentReal t' alpha) -
          mixedCoeffUncurry (D.limitMomentReal t alpha)))) := by
    intro alpha halpha
    have C := D.C 1 zero_lt_one
    have ha := hsub halpha
    have htend := (D.regMomentLp_tendsto ⟨t', ht'⟩ ha).sub
      (D.regMomentLp_tendsto ⟨t, ht⟩ ha)
    rw [D.limitMomentReal_of_mem ht', D.limitMomentReal_of_mem ht]
    have hunweight := (continuous_sobolevUnweightCoeff (d := d) D.q0 C.hq0.nonneg).continuousAt
      |>.tendsto.comp htend
    have hnorm := hunweight.norm
    have hml := D.limitMoment_aestronglyMeasurable ⟨t, ht⟩ alpha
    have hml' := D.limitMoment_aestronglyMeasurable ⟨t', ht'⟩ alpha
    have hfl := D.limitMoment_weightedCoeffSq_ne_top ⟨t, ht⟩ ha
    have hfl' := D.limitMoment_weightedCoeffSq_ne_top ⟨t', ht'⟩ ha
    have hcoordt : (D.limitCurve ⟨t, ht⟩) ⟨alpha, ha⟩ =
        (memLp_two_sobolevMulCoeff D.q0 hml hfl).toLp
          (mixedCoeffUncurry (sobolevMulCoeff D.q0
            (D.limitMoment ⟨t, ht⟩ alpha))) := by
      apply Lp.ext
      filter_upwards [(memLp_two_sobolevMulCoeff D.q0 hml hfl).coeFn_toLp] with p hp
      rw [hp, D.limitMoment_of_mem ⟨t, ht⟩ ha]
      exact (congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0
        (D.limitCurve ⟨t, ht⟩) ⟨alpha, ha⟩) p).symm
    have hcoordt' : (D.limitCurve ⟨t', ht'⟩) ⟨alpha, ha⟩ =
        (memLp_two_sobolevMulCoeff D.q0 hml' hfl').toLp
          (mixedCoeffUncurry (sobolevMulCoeff D.q0
            (D.limitMoment ⟨t', ht'⟩ alpha))) := by
      apply Lp.ext
      filter_upwards [(memLp_two_sobolevMulCoeff D.q0 hml' hfl').coeFn_toLp] with p hp
      rw [hp, D.limitMoment_of_mem ⟨t', ht'⟩ ha]
      exact (congrFun (sobolevMulCoeff_xlowCoeffRep P D.q0
        (D.limitCurve ⟨t', ht'⟩) ⟨alpha, ha⟩) p).symm
    have hlim : sobolevUnweightCoeff (d := d) D.q0 C.hq0.nonneg
          ((D.limitCurve ⟨t', ht'⟩) ⟨alpha, ha⟩ -
            (D.limitCurve ⟨t, ht⟩) ⟨alpha, ha⟩) =
        (memLp_two_of_weightedCoeffSq_zero_ne_top hml'
            (weightedCoeffSq_ne_top_of_exponent_le C.hq0.nonneg _ hfl')).toLp
              (mixedCoeffUncurry (D.limitMoment ⟨t', ht'⟩ alpha)) -
          (memLp_two_of_weightedCoeffSq_zero_ne_top hml
            (weightedCoeffSq_ne_top_of_exponent_le C.hq0.nonneg _ hfl)).toLp
              (mixedCoeffUncurry (D.limitMoment ⟨t, ht⟩ alpha)) := by
      rw [sobolevUnweightCoeff_sub, hcoordt', hcoordt]
      rw [sobolevUnweightCoeff_toLp D.q0 C.hq0.nonneg _ hml' hfl',
        sobolevUnweightCoeff_toLp D.q0 C.hq0.nonneg _ hml hfl]
    have hlimval : ‖sobolevUnweightCoeff (d := d) D.q0 C.hq0.nonneg
          ((D.limitCurve ⟨t', ht'⟩) ⟨alpha, ha⟩ -
            (D.limitCurve ⟨t, ht⟩) ⟨alpha, ha⟩)‖
        = sobolevNormQ 0 (mixedCoeffUncurry (D.limitMoment ⟨t', ht'⟩ alpha) -
            mixedCoeffUncurry (D.limitMoment ⟨t, ht⟩ alpha)) := by
      rw [hlim, ← MemLp.toLp_sub]
      exact norm_toLp_eq_sobolevNormQ_zero
        (c := D.limitMoment ⟨t', ht'⟩ alpha - D.limitMoment ⟨t, ht⟩ alpha) _
    rw [← hlimval]
    apply hnorm.congr'
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have Ct := D.C eps heps
    have hmt := (D.S eps).hmeas t alpha
    have hmt' := (D.S eps).hmeas t' alpha
    have hft := Ct.hfinXlow ht ha
    have hft' := Ct.hfinXlow ht' ha
    have hreg : sobolevUnweightCoeff (d := d) D.q0 C.hq0.nonneg
          ((regXlowPoint P D.S D.C t' ht' eps) ⟨alpha, ha⟩ -
            (regXlowPoint P D.S D.C t ht eps) ⟨alpha, ha⟩) =
        (memLp_two_of_weightedCoeffSq_zero_ne_top hmt'
            (weightedCoeffSq_ne_top_of_exponent_le C.hq0.nonneg _ hft')).toLp
              (mixedCoeffUncurry ((D.S eps).a t' alpha)) -
          (memLp_two_of_weightedCoeffSq_zero_ne_top hmt
            (weightedCoeffSq_ne_top_of_exponent_le C.hq0.nonneg _ hft)).toLp
              (mixedCoeffUncurry ((D.S eps).a t alpha)) := by
      rw [sobolevUnweightCoeff_sub, regXlowPoint_of_pos P D.S D.C _ ht' heps,
        regXlowPoint_of_pos P D.S D.C _ ht heps]
      rw [show (xlowLpOf P D.q0 ((D.S eps).a t') ((D.S eps).hmeas t')
          (fun beta hbeta => Ct.hfinXlow ht' hbeta)) ⟨alpha, ha⟩ =
          (memLp_two_sobolevMulCoeff D.q0 hmt' hft').toLp
            (mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t' alpha))) from rfl]
      rw [show (xlowLpOf P D.q0 ((D.S eps).a t) ((D.S eps).hmeas t)
          (fun beta hbeta => Ct.hfinXlow ht hbeta)) ⟨alpha, ha⟩ =
          (memLp_two_sobolevMulCoeff D.q0 hmt hft).toLp
            (mixedCoeffUncurry (sobolevMulCoeff D.q0 ((D.S eps).a t alpha))) from rfl]
      rw [sobolevUnweightCoeff_toLp D.q0 C.hq0.nonneg _ hmt' hft',
        sobolevUnweightCoeff_toLp D.q0 C.hq0.nonneg _ hmt hft]
    simp only [Function.comp_apply]
    rw [hreg, ← MemLp.toLp_sub]
    exact norm_toLp_eq_sobolevNormQ_zero
      (c := (D.S eps).a t' alpha - (D.S eps).a t alpha) _
  simp only [xscatNorm]
  exact tendsto_finsetSum (multiIndexLeDeg d N) fun alpha halpha => hcoord alpha halpha

/-- Passage of the regularized increment estimate to the retained coefficient limit. -/
theorem EpsilonLimitEquationSetup.retained_increment_le_fieldMass {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {N : ℕ} (hN : N ≤ Nat.floor P.m)
    {BE t t' : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ eps : ℝ, 0 < eps → ∀ tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      EnergyBootstrap.enerFun P (fun s alpha => mixedCoeffUncurry
        ((D.toEpsilonLimitSetup.S eps).a s alpha)) tau ≤ BE)
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.toEpsilonLimitSetup.T) :
    xscatNorm N (fun alpha =>
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal t' alpha) -
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal t alpha)) ≤
      retainedRhsConst d N *
        (retainedSobNorm N 1 (D.toEpsilonLimitSetup.S 1).f0 + BE) *
        ∫ tau in Set.Ioc t t', (1 + tau) * retainedFieldMass
          (bareFieldCoeff D.toEpsilonLimitSetup.W
            (D.toEpsilonLimitSetup.limitCoeffRep tau) tau) := by
  let D0 := D.toEpsilonLimitSetup
  have htmem : t ∈ Set.Icc (0 : ℝ) D0.T := ⟨ht, htt.trans htT⟩
  have htmem' : t' ∈ Set.Icc (0 : ℝ) D0.T := ⟨ht.trans htt, htT⟩
  have hleft := D0.tendsto_xscatNorm_increment hN htmem htmem'
  have hright := (D0.tendsto_integral_retainedFieldMass ht htt htT).const_mul
    (retainedRhsConst d N * (retainedSobNorm N 1 (D0.S 1).f0 + BE))
  have hineq : ∀ᶠ eps in 𝓝[Set.Ioi (0 : ℝ)] 0,
      xscatNorm N (fun alpha => mixedCoeffUncurry ((D0.S eps).a t' alpha) -
        mixedCoeffUncurry ((D0.S eps).a t alpha)) ≤
      retainedRhsConst d N * (retainedSobNorm N 1 (D0.S 1).f0 + BE) *
        ∫ tau in Set.Ioc t t', (1 + tau) * retainedFieldMass
          (fieldCoeff eps D0.W ((D0.S eps).a tau 0) tau) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    rw [← D0.hf0 eps 1]
    exact D.reg_increment_le hN hBE heps (hener eps heps) ht htt htT
  exact le_of_tendsto_of_tendsto hleft hright hineq

/-- Coefficient field mass inherits the punctured-density radius drop, without a scattering bundle.
The harmless forward-time hypothesis matches the increment consumer. -/
theorem retainedFieldMass_le_stream_decay (P : LDParameters d) (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) {C_W gamma t g : ℝ}
    (hCW : 0 < C_W) (hgamma : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (_ht : 0 ≤ t) (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf)
    (hs : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t) P.s k (t • latticeToEuclidean k) *
        ‖bareTrace b t k‖) ^ 2) :
    retainedFieldMass (bareFieldCoeff W b t) ≤
      (d : ℝ) * C_W * latticeBracketConst d (P.sigma - 1) *
        (Real.exp (-(g * jbr t ^ P.s)) * streamDensityNorm P b t) := by
  classical
  let rho : LatticeVec d → ℂ := bareTrace b t
  let rho' : LatticeVec d → ℂ := punctureZeroMode rho
  have hsig : (d : ℝ) / 2 < P.sigma - 1 := half_dim_lt_sigma_sub_one P
  have hlam : 0 ≤ lam P t - g := by have := lamInf_lt_lam P t; linarith
  have hs' : Summable fun k : LatticeVec d =>
      (sobolevGevreyWeight P.sigma (lam P t - g) P.s k (t • latticeToEuclidean k) *
        ‖rho' k‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hs
    apply pow_le_pow_left₀
      (mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _))
    exact mul_le_mul (sobolevGevreyWeight_mono_lam (by linarith) _ _ _ _)
      (norm_punctureZeroMode_le rho k) (norm_nonneg _)
      (sobolevGevreyWeight_nonneg _ _ _ _ _)
  obtain ⟨hsE, hbE⟩ :=
    Nonlinear.field_l1_le_one_bracket hsig hlam hCW hgamma t W rho' hW hs'
  have hcomp : ∀ (j : Fin d) (k : LatticeVec d),
      ‖bareFieldCoeff W b t k j‖ ≤ latticeBracket k * ‖fieldSymbol W rho' k‖ := by
    intro j k
    have hvec : ‖bareFieldCoeff W b t k j‖ ≤ ‖fieldSymbol W rho' k‖ := by
      rw [norm_bareFieldCoeff, norm_fieldSymbol]
      by_cases hk : k = 0
      · subst hk
        simp
      · change |(k j : ℝ)| * ‖W k‖ * ‖rho k‖ ≤
          latticeNorm k * ‖W k‖ * ‖punctureZeroMode rho k‖
        rw [punctureZeroMode_of_ne hk]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (abs_intCast_le_latticeNorm k j) (norm_nonneg _))
          (norm_nonneg _)
    exact hvec.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_latticeBracket k))
  have hcomponent : ∀ j : Fin d, (∑' k : LatticeVec d, ‖bareFieldCoeff W b t k j‖) ≤
      C_W * latticeBracketConst d (P.sigma - 1) *
        Background.streamNormA P.sigma (lam P t - g) P.s t rho' := by
    intro j
    have hscomp := Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (hcomp j) hsE
    exact (Summable.tsum_le_tsum (hcomp j) hscomp hsE).trans hbE
  have hdrop := streamNormA_punctured_radius_drop_le (s_pos P).le hg0 rho hs
  have hC : 0 ≤ C_W * latticeBracketConst d (P.sigma - 1) :=
    mul_nonneg hCW.le (latticeBracketConst_pos hsig).le
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc
    retainedFieldMass (bareFieldCoeff W b t) ≤
        ∑ _j : Fin d, C_W * latticeBracketConst d (P.sigma - 1) *
          Background.streamNormA P.sigma (lam P t - g) P.s t rho' :=
      Finset.sum_le_sum fun j _ => hcomponent j
    _ = (d : ℝ) * (C_W * latticeBracketConst d (P.sigma - 1) *
          Background.streamNormA P.sigma (lam P t - g) P.s t rho') := by simp
    _ ≤ (d : ℝ) * (C_W * latticeBracketConst d (P.sigma - 1) *
          (Real.exp (-(g * jbr t ^ P.s)) * streamDensityNorm P b t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdrop hC) hd
    _ = _ := by ring

/-- Coefficient-to-physical normalization for the contracted increment constant. -/
def retainedEnvelopeConst (d N : ℕ) (B0 BE : ℝ) : ℝ :=
  retainedRhsConst d N * (B0 + BE) * ((d : ℝ) / fourierModeNormalization d)

theorem retainedEnvelopeConst_nonneg (d N : ℕ) {B0 BE : ℝ}
    (hB0 : 0 ≤ B0) (hBE : 0 ≤ BE) : 0 ≤ retainedEnvelopeConst d N B0 BE := by
  unfold retainedEnvelopeConst
  exact mul_nonneg (mul_nonneg (retainedRhsConst_pos d N).le (add_nonneg hB0 hBE))
    (div_nonneg (Nat.cast_nonneg d) (fourierModeNormalization_nonneg d))

/-- The retained increment estimate with the limiting coefficient field replaced by the source's
physical field envelope.  The one-order margin is exactly the margin used by the retained output. -/
theorem EpsilonLimitEquationSetup.retained_increment_le_envelope {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {N : ℕ} (hN : N + 1 ≤ Nat.floor P.m)
    {BE t t' g : ℝ} (hBE : 0 ≤ BE)
    (hener : ∀ eps : ℝ, 0 < eps → ∀ tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      EnergyBootstrap.enerFun P (fun s alpha => mixedCoeffUncurry
        ((D.toEpsilonLimitSetup.S eps).a s alpha)) tau ≤ BE)
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.toEpsilonLimitSetup.T)
    (hg0 : 0 ≤ g) (hg : g ≤ P.lamInf)
    (hs : ∀ tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      Summable fun k : LatticeVec d =>
        (sobolevGevreyWeight P.sigma (lam P tau) P.s k
          (tau • latticeToEuclidean k) *
          ‖bareTrace (D.toEpsilonLimitSetup.limitCoeffRep tau) tau k‖) ^ 2)
    (henv : IntegrableOn (fun tau => streamFieldEnvelope P
      D.toEpsilonLimitSetup.C_W (D.toEpsilonLimitSetup.limitCoeffRep tau) g tau)
      (Set.Ioc t t')) :
    xscatNorm N (fun alpha =>
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal t' alpha) -
      mixedCoeffUncurry (D.toEpsilonLimitSetup.limitMomentReal t alpha)) ≤
      retainedEnvelopeConst d N
        (retainedSobNorm N 1 (D.toEpsilonLimitSetup.S 1).f0) BE *
        ∫ tau in Set.Ioc t t', streamFieldEnvelope P
          D.toEpsilonLimitSetup.C_W (D.toEpsilonLimitSetup.limitCoeffRep tau) g tau := by
  let D0 := D.toEpsilonLimitSetup
  have hbase := D.retained_increment_le_fieldMass (Nat.le_of_succ_le hN) hBE hener ht htt htT
  have C := D0.C 1 zero_lt_one
  have hpoint : ∀ tau ∈ Set.Ioc t t',
      (1 + tau) * retainedFieldMass
        (bareFieldCoeff D0.W (D0.limitCoeffRep tau) tau) ≤
      ((d : ℝ) / fourierModeNormalization d) *
        streamFieldEnvelope P D0.C_W (D0.limitCoeffRep tau) g tau := by
    intro tau htau
    have htau : tau ∈ Set.Icc (0 : ℝ) D0.T :=
      ⟨ht.trans htau.1.le, htau.2.trans htT⟩
    have hf := retainedFieldMass_le_stream_decay P D0.W (D0.limitCoeffRep tau)
      C.hCW C.hgam C.hW htau.1 hg0 hg (hs tau htau)
    calc
      (1 + tau) * retainedFieldMass
          (bareFieldCoeff D0.W (D0.limitCoeffRep tau) tau)
          ≤ (1 + tau) * ((d : ℝ) * D0.C_W * latticeBracketConst d (P.sigma - 1) *
            (Real.exp (-(g * jbr tau ^ P.s)) *
              streamDensityNorm P (D0.limitCoeffRep tau) tau)) :=
        mul_le_mul_of_nonneg_left hf (by linarith [htau.1])
      _ = ((d : ℝ) / fourierModeNormalization d) *
          streamFieldEnvelope P D0.C_W (D0.limitCoeffRep tau) g tau := by
        have hfmn : fourierModeNormalization d ≠ 0 := (fourierModeNormalization_pos d).ne'
        rw [streamFieldEnvelope, scatFieldConst]
        field_simp
  have hint : ∫ tau in Set.Ioc t t', (1 + tau) * retainedFieldMass
        (bareFieldCoeff D0.W (D0.limitCoeffRep tau) tau) ≤
      ((d : ℝ) / fourierModeNormalization d) *
        ∫ tau in Set.Ioc t t', streamFieldEnvelope P D0.C_W
          (D0.limitCoeffRep tau) g tau := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (D0.integrableOn_retainedFieldMass t t' ht htt htT)
      (henv.const_mul _) measurableSet_Ioc hpoint
  refine hbase.trans (le_trans (mul_le_mul_of_nonneg_left hint
    (mul_nonneg (retainedRhsConst_pos d N).le
      (add_nonneg (retainedSobNorm_nonneg N 1 _) hBE))) (le_of_eq ?_))
  rw [retainedEnvelopeConst]
  ring

end

end LandauDamping.Limit
