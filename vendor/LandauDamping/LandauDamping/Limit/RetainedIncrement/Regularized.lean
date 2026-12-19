import LandauDamping.Limit.EpsilonLimit.Equation
import LandauDamping.Limit.RetainedIncrement.Norm
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
import LandauDamping.Limit.EpsilonLimit.PointwiseUniform
import LandauDamping.Limit.Existence.Barrier.L2Class

/-! # Two-time regularized increment identities

The initial endpoint is included by subtracting the actual regularized Duhamel identities.
No differentiability of a limiting high-moment representative is asserted.
Implementation checkpoint: elaboration is deferred under the user's no-build instruction.
-/

namespace LandauDamping.Limit

open CylinderFourier FieldTrace Filter Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal Topology

noncomputable section

variable {d : ℕ}

/-- Joint measurability of the actual regularized retained moment on forward time. -/
theorem EpsilonLimitSetup.regMoment_joint_measurable {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m)) :
    Measurable (fun p : Set.Ici (0 : ℝ) × CoeffIndex d d =>
      (D.S eps).a p.1 alpha p.2.1 p.2.2) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : Set.Ici (0 : ℝ)) (p : CoeffIndex d d) => (D.S eps).a t alpha p.1 p.2) ?_ ?_
  · intro p
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((D.S eps).heqn (t : ℝ) t.property alpha ha p.1 p.2).continuousAt.comp
      continuous_subtype_val.continuousAt
  · intro t
    exact measurable_from_prod_countable_right fun k =>
      (D.continuous_regMoment_freq heps t.property ha k).measurable

/-- Joint measurability of the regularized right-hand side on the positive part of the horizon.
It is obtained as the pointwise limit of forward time difference quotients of the measurable
moment curve, so no separate measurable-shear interface is required. -/
theorem EpsilonLimitEquationSetup.regRhs_joint_measurable {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {eps : ℝ} (heps : 0 < eps)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    {t0 t1 : ℝ} (ht0 : 0 ≤ t0) :
    AEStronglyMeasurable
      (Function.uncurry fun (p : CoeffIndex d d) (t : ℝ) =>
        mixedCoeffUncurry (regProfileRhs eps D.toEpsilonLimitSetup.W
          (D.toEpsilonLimitSetup.S eps).f0 t
          ((D.toEpsilonLimitSetup.S eps).a t) alpha) p)
      ((coeffMeasure d d).prod (volume.restrict (Set.Ioc t0 t1))) := by
  let h : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let q : ℕ → CoeffIndex d d × ℝ → ℂ := fun n z =>
    (h n)⁻¹ •
      ((D.toEpsilonLimitSetup.S eps).a (max 0 z.2 + h n) alpha z.1.1 z.1.2 -
        (D.toEpsilonLimitSetup.S eps).a (max 0 z.2) alpha z.1.1 z.1.2)
  have hhpos : ∀ n, 0 < h n := by
    intro n
    dsimp [h]
    positivity
  have hq : ∀ n, AEStronglyMeasurable (q n)
      ((coeffMeasure d d).prod (volume.restrict (Set.Ioc t0 t1))) := by
    intro n
    have hm := D.toEpsilonLimitSetup.regMoment_joint_measurable heps ha
    have hclock : Measurable (fun z : CoeffIndex d d × ℝ => max 0 z.2 + h n) :=
      (measurable_const.max measurable_snd).fun_add measurable_const
    have hm1 : Measurable (fun z : CoeffIndex d d × ℝ =>
        (D.toEpsilonLimitSetup.S eps).a (max 0 z.2 + h n) alpha z.1.1 z.1.2) :=
      hm.comp (show Measurable (fun z : CoeffIndex d d × ℝ =>
        ((⟨max 0 z.2 + h n, Set.mem_Ici.mpr
            (add_nonneg (le_max_left _ _) (hhpos n).le)⟩ : Set.Ici (0 : ℝ)),
          z.1)) from
        hclock.subtype_mk.prodMk measurable_fst)
    have hm0 : Measurable (fun z : CoeffIndex d d × ℝ =>
        (D.toEpsilonLimitSetup.S eps).a (max 0 z.2) alpha z.1.1 z.1.2) :=
      hm.comp (show Measurable (fun z : CoeffIndex d d × ℝ =>
        ((⟨max 0 z.2, Set.mem_Ici.mpr (le_max_left _ _)⟩ : Set.Ici (0 : ℝ)), z.1)) from
        ((measurable_const.max measurable_snd).subtype_mk).prodMk measurable_fst)
    exact (hm1.sub hm0).aestronglyMeasurable.const_smul ((h n)⁻¹ : ℝ)
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop) hq ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with z hz
  have hz2 : (0 : ℝ) ≤ z.2 := ht0.trans hz.1.le
  have hz0 : max 0 z.2 = z.2 := max_eq_right hz2
  have hune : ∀ n, z.2 + h n ≠ z.2 := fun n hn => by
    have := hhpos n
    linarith
  have hutend : Tendsto (fun n => z.2 + h n) atTop (𝓝[≠] z.2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hune)
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbase : Tendsto (fun n : ℕ => z.2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 z.2) := by
      simpa only [add_zero] using h0.const_add z.2
    exact hbase
  have hd := (D.toEpsilonLimitSetup.S eps).heqn z.2 hz2 alpha ha z.1.1 z.1.2
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).comp hutend
  refine hsl.congr ?_
  intro n
  have hne : z.2 + h n - z.2 = h n := by ring
  simp only [Function.comp_apply, slope_def_module, hne, q, hz0]

/-- Each regularized field coefficient is measurable on the supplied horizon.
This uses parameter-integral measurability, not differentiation of the field. -/
theorem EpsilonLimitSetup.regField_measurable {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps)
    (k : LatticeVec d) (j : Fin d) :
    Measurable (fun t : Set.Icc (0 : ℝ) D.T =>
      fieldCoeff eps D.W ((D.S eps).a t 0) t k j) := by
  have hzero : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    mem_multiIndexLeDeg.mpr (by simp)
  have hm : Measurable
      (fun p : Set.Icc (0 : ℝ) D.T × EuclideanSpace ℝ (Fin d) =>
        (D.S eps).a p.1 0 k p.2) := by
    exact (D.regMoment_joint_measurable heps hzero).comp
      (show Measurable (fun p : Set.Icc (0 : ℝ) D.T × EuclideanSpace ℝ (Fin d) =>
        ((⟨p.1, p.1.property.1⟩ : Set.Ici (0 : ℝ)), (k, p.2))) by fun_prop)
  have hkern : Measurable
      (fun p : Set.Icc (0 : ℝ) D.T × EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat eps ((p.1 : ℝ) • latticeToEuclidean k - p.2) : ℂ)) := by
    exact Complex.measurable_ofReal.comp ((Density.continuous_thetaepsHeat eps).measurable.comp
      (show Measurable (fun p : Set.Icc (0 : ℝ) D.T × EuclideanSpace ℝ (Fin d) =>
        (p.1 : ℝ) • latticeToEuclidean k - p.2) by fun_prop))
  have hint := (hkern.mul hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  exact measurable_const.mul (measurable_const.mul hint.measurable)

/-- Measurability of the summable coefficient field mass at positive regularization. -/
theorem EpsilonLimitSetup.regRetainedFieldMass_measurable {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps) :
    Measurable (fun t : Set.Icc (0 : ℝ) D.T =>
      retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a t 0) t)) := by
  classical
  let u : LatticeVec d → ℝ := fun k =>
    bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0)
  have hu : Summable u :=
    (summable_latticeBracket_rpow_neg_of_lt (D.C 1 zero_lt_one).hq0.1).mul_left _
  apply Finset.measurable_sum
  intro j _
  have hsum : Measurable (fun t : Set.Icc (0 : ℝ) D.T =>
      ∑' k : LatticeVec d, ENNReal.ofReal ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖) :=
    Measurable.tsum fun k => ENNReal.measurable_ofReal.comp (D.regField_measurable heps k j).norm
  have hm := ENNReal.measurable_toReal.comp hsum
  convert hm using 1
  funext t
  have hs : Summable fun k => ‖fieldCoeff eps D.W ((D.S eps).a t 0) t k j‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => D.norm_fieldCoeff_reg_le heps t.property k j) hu
  simp only [Function.comp_def]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg fun k => norm_nonneg _)]

/-- Integrability of the weighted regularized field mass on any forward subinterval. -/
theorem EpsilonLimitSetup.integrableOn_regRetainedFieldMass {P : LDParameters d}
    (D : EpsilonLimitSetup P) {eps : ℝ} (heps : 0 < eps)
    (t t' : ℝ) (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.T) :
    IntegrableOn (fun tau => (1 + tau) *
      retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau)) (Set.Ioc t t') := by
  classical
  let u : LatticeVec d → ℝ := fun k =>
    bareFieldDecayConst d P D.q0 D.C_W D.gamma D.M * latticeBracket k ^ (-D.q0)
  have hu : Summable u :=
    (summable_latticeBracket_rpow_neg_of_lt (D.C 1 zero_lt_one).hq0.1).mul_left _
  let B : ℝ := (1 + |D.T|) * |(d : ℝ) * ∑' k, u k|
  have hmass : ∀ tau ∈ Set.Icc (0 : ℝ) D.T,
      retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau) ≤
        |(d : ℝ) * ∑' k, u k| := by
    intro tau htau
    have hj : ∀ j : Fin d,
        (∑' k, ‖fieldCoeff eps D.W ((D.S eps).a tau 0) tau k j‖) ≤ ∑' k, u k := by
      intro j
      have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => D.norm_fieldCoeff_reg_le heps htau k j) hu
      exact Summable.tsum_le_tsum (fun k => D.norm_fieldCoeff_reg_le heps htau k j) hs hu
    calc
      retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau) ≤
          ∑ _j : Fin d, ∑' k, u k := Finset.sum_le_sum fun j _ => hj j
      _ = (d : ℝ) * ∑' k, u k := by simp
      _ ≤ _ := le_abs_self _
  have hm : Measurable (fun tau : Set.Icc (0 : ℝ) D.T =>
      (1 + (tau : ℝ)) * retainedFieldMass (fieldCoeff eps D.W ((D.S eps).a tau 0) tau)) :=
    (measurable_const.add measurable_subtype_coe).mul (D.regRetainedFieldMass_measurable heps)
  obtain ⟨f, hf, hfeq⟩ :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).exists_measurable_extend hm
      (fun _ => inferInstance)
  have hae : f =ᵐ[volume.restrict (Set.Ioc t t')]
      (fun tau => (1 + tau) * retainedFieldMass
        (fieldCoeff eps D.W ((D.S eps).a tau 0) tau)) := by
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

/-- **Superadditivity of the lower integral over a `Finset`.**

`MeasureTheory.le_lintegral_add` iterated.  No measurability is needed: the lower integral is a
supremum over simple functions below the integrand, and that supremum is superadditive. -/
theorem sum_lintegral_le_lintegral_sum {iota : Type*} {mu : Measure ℝ} (s : Finset iota)
    (F : iota → ℝ → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, F i x ∂mu) ≤ ∫⁻ x, ∑ i ∈ s, F i x ∂mu := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi]
  refine le_trans (add_le_add le_rfl ih) ?_
  refine le_trans (le_lintegral_add _ _) (le_of_eq (lintegral_congr fun x => ?_))
  rw [Finset.sum_insert hi]

/-- Two-time form of the retained regularized Duhamel identity, including time zero. -/
theorem EpsilonLimitEquationSetup.regDuhamel_sub {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {eps t t' : ℝ} (heps : 0 < eps)
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.toEpsilonLimitSetup.T)
    {alpha : Fin d → ℕ} (ha : alpha ∈ multiIndexLeDeg d (Nat.floor P.m))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    (D.toEpsilonLimitSetup.S eps).a t' alpha k eta -
        (D.toEpsilonLimitSetup.S eps).a t alpha k eta =
      ∫ tau in Set.Ioc t t', regProfileRhs eps D.toEpsilonLimitSetup.W
        (D.toEpsilonLimitSetup.S eps).f0 tau
        ((D.toEpsilonLimitSetup.S eps).a tau) alpha k eta := by
  have hmem : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := ⟨ht, htt.trans htT⟩
  have hmem' : t' ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := ⟨ht.trans htt, htT⟩
  have hid := intervalIntegral.integral_interval_sub_left
    (D.rhs_intervalIntegrable eps heps t' hmem' alpha ha k eta)
    (D.rhs_intervalIntegrable eps heps t hmem alpha ha k eta)
  rw [intervalIntegral.integral_of_le htt] at hid
  rw [D.regDuhamel heps hmem' ha k eta, D.regDuhamel heps hmem ha k eta, ← hid]
  ring

/-- The regularized two-time increment is controlled by the time integral of the actual
coefficient-field mass.  The retained RHS estimate is summed before time Minkowski, so its
combinatorial constant is paid exactly once. -/
theorem EpsilonLimitEquationSetup.reg_increment_le {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {N : ℕ} (hN : N ≤ Nat.floor P.m)
    {BE eps t t' : ℝ} (hBE : 0 ≤ BE) (heps : 0 < eps)
    (hener : ∀ tau ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T,
      EnergyBootstrap.enerFun P (fun s alpha => mixedCoeffUncurry
        ((D.toEpsilonLimitSetup.S eps).a s alpha)) tau ≤ BE)
    (ht : 0 ≤ t) (htt : t ≤ t') (htT : t' ≤ D.toEpsilonLimitSetup.T) :
    xscatNorm N (fun alpha =>
      mixedCoeffUncurry ((D.toEpsilonLimitSetup.S eps).a t' alpha) -
      mixedCoeffUncurry ((D.toEpsilonLimitSetup.S eps).a t alpha)) ≤
      retainedRhsConst d N *
        (retainedSobNorm N 1 (D.toEpsilonLimitSetup.S eps).f0 + BE) *
        ∫ tau in Set.Ioc t t', (1 + tau) * retainedFieldMass
          (fieldCoeff eps D.toEpsilonLimitSetup.W
            ((D.toEpsilonLimitSetup.S eps).a tau 0) tau) := by
  classical
  let D0 := D.toEpsilonLimitSetup
  have hsub : multiIndexLeDeg d N ⊆ multiIndexLeDeg d (Nat.floor P.m) :=
    fun alpha ha => mem_multiIndexLeDeg.mpr ((mem_multiIndexLeDeg.mp ha).trans hN)
  have hE : ∀ tau ∈ Set.Icc (0 : ℝ) D0.T, ∀ j : Fin d,
      Summable fun k : LatticeVec d => ‖fieldCoeff eps D0.W ((D0.S eps).a tau 0) tau k j‖ := by
    intro tau htau j
    let u : LatticeVec d → ℝ := fun k =>
      bareFieldDecayConst d P D0.q0 D0.C_W D0.gamma D0.M * latticeBracket k ^ (-D0.q0)
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => D0.norm_fieldCoeff_reg_le heps htau k j)
      ((summable_latticeBracket_rpow_neg_of_lt (D0.C 1 zero_lt_one).hq0.1).mul_left _)
  have hdata : ∀ tau ∈ Set.Icc (0 : ℝ) D0.T,
      (∀ alpha ∈ multiIndexLeDeg d N, MemLp
        (mixedCoeffUncurry (regProfileRhs eps D0.W (D0.S eps).f0 tau
          ((D0.S eps).a tau) alpha)) 2 (coeffMeasure d d)) ∧
      (∑ alpha ∈ multiIndexLeDeg d N, eLpNorm
        (mixedCoeffUncurry (regProfileRhs eps D0.W (D0.S eps).f0 tau
          ((D0.S eps).a tau) alpha)) 2 (coeffMeasure d d)) ≤
        ENNReal.ofReal (retainedRhsConst d N *
          (retainedSobNorm N 1 (D0.S eps).f0 + BE) * (1 + tau) *
          retainedFieldMass (fieldCoeff eps D0.W ((D0.S eps).a tau 0) tau)) := by
    intro tau htau
    have C := D0.C eps heps
    have ha := retained_h1_le_energy (N := N) hN tau ((D0.S eps).a tau)
      (fun alpha _ => (D0.S eps).hmeas tau alpha)
      (fun alpha halpha => (C.hfin tau (Set.mem_Ici.mpr htau.1) alpha halpha).2)
    have hf0fin : ∀ alpha ∈ multiIndexLeDeg d N,
        weightedCoeffSq (sobolevWeight 1)
          (mixedCoeffUncurry ((D0.S eps).f0 alpha)) ≠ ⊤ := by
      intro alpha halpha
      have hq0d : (d : ℝ) < D0.q0 := C.hq0.1
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      exact weightedCoeffSq_ne_top_of_exponent_le
        (by linarith) _ (C.hf0 alpha (hsub halpha)).2
    have hrhs := regProfileRhs_retained_eLpNorm_le heps htau.1 D0.W
      ((D0.S eps).a tau) (D0.S eps).f0 ha.1 ha.2.1
      (fun alpha _ => C.hf0meas alpha) hf0fin (hE tau htau)
    refine ⟨hrhs.1, hrhs.2.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    have hA := ha.2.2.trans (hener tau htau)
    have h1tau : (0 : ℝ) ≤ 1 + tau := by linarith [htau.1]
    have hstep : retainedRhsConst d N *
        (retainedSobNorm N 1 (D0.S eps).f0 + retainedSobNorm N 1 ((D0.S eps).a tau))
        ≤ retainedRhsConst d N * (retainedSobNorm N 1 (D0.S eps).f0 + BE) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (retainedSobNorm N 1 (D0.S eps).f0)) hA)
        (retainedRhsConst_pos d N).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hstep h1tau) (retainedFieldMass_nonneg _)
  -- Minkowski over the time parameter, then the finite retained sum against the time integral.
  set C1 : ℝ := retainedRhsConst d N * (retainedSobNorm N 1 (D0.S eps).f0 + BE) with hC1def
  have hC1nn : (0 : ℝ) ≤ C1 :=
    mul_nonneg (retainedRhsConst_pos d N).le
      (add_nonneg (retainedSobNorm_nonneg N 1 _) hBE)
  set mfun : ℝ → ℝ := fun tau => (1 + tau) * retainedFieldMass
    (fieldCoeff eps D0.W ((D0.S eps).a tau 0) tau) with hmdef
  have hmInt : IntegrableOn mfun (Set.Ioc t t') :=
    D0.integrableOn_regRetainedFieldMass heps t t' ht htt htT
  have hmnn : 0 ≤ᵐ[volume.restrict (Set.Ioc t t')] fun tau => C1 * mfun tau := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with tau htau
    have htau0 : (0 : ℝ) ≤ tau := ht.trans htau.1.le
    exact mul_nonneg hC1nn
      (mul_nonneg (by linarith) (retainedFieldMass_nonneg _))
  set G : (Fin d → ℕ) → ℝ → ℝ≥0∞ := fun alpha tau =>
    eLpNorm (mixedCoeffUncurry (regProfileRhs eps D0.W (D0.S eps).f0 tau
      ((D0.S eps).a tau) alpha)) 2 (coeffMeasure d d) with hGdef
  have hGsum : ∀ tau ∈ Set.Ioc t t',
      (∑ alpha ∈ multiIndexLeDeg d N, G alpha tau) ≤ ENNReal.ofReal (C1 * mfun tau) := by
    intro tau htau
    have h := (hdata tau ⟨ht.trans htau.1.le, htau.2.trans htT⟩).2
    refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [hC1def, hmdef]
    ring
  have hlintMaj : (∫⁻ tau in Set.Ioc t t', ENNReal.ofReal (C1 * mfun tau)) ≠ ⊤ := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hmInt.const_mul C1) hmnn]
    exact ENNReal.ofReal_ne_top
  have hlintSum : (∫⁻ tau in Set.Ioc t t',
      ∑ alpha ∈ multiIndexLeDeg d N, G alpha tau) ≠ ⊤ :=
    ne_top_of_le_ne_top hlintMaj (setLIntegral_mono' measurableSet_Ioc hGsum)
  have hGfin : ∀ alpha ∈ multiIndexLeDeg d N,
      (∫⁻ tau in Set.Ioc t t', G alpha tau) ≠ ⊤ := by
    intro alpha halpha
    refine ne_top_of_le_ne_top hlintSum (lintegral_mono fun tau => ?_)
    exact Finset.single_le_sum (f := fun beta : Fin d → ℕ => G beta tau)
      (fun beta _ => zero_le) halpha
  have key : ∀ alpha ∈ multiIndexLeDeg d N,
      sobolevNormQ 0 (mixedCoeffUncurry ((D0.S eps).a t' alpha) -
          mixedCoeffUncurry ((D0.S eps).a t alpha)) ≤
        (∫⁻ tau in Set.Ioc t t', G alpha tau).toReal := by
    intro alpha halpha
    have hftc := FunctionSpaces.eLpNorm_integral_le_lintegral_eLpNorm_general
      (mu := coeffMeasure d d) (nu := volume.restrict (Set.Ioc t t')) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num)
      (D.regRhs_joint_measurable heps (hsub halpha) (t0 := t) (t1 := t') ht)
      (hGfin alpha halpha)
    have hduh : (fun p : CoeffIndex d d => ∫ tau in Set.Ioc t t',
        mixedCoeffUncurry (regProfileRhs eps D0.W (D0.S eps).f0 tau
          ((D0.S eps).a tau) alpha) p) =
        mixedCoeffUncurry ((D0.S eps).a t' alpha) -
          mixedCoeffUncurry ((D0.S eps).a t alpha) := by
      funext p
      exact (D.regDuhamel_sub heps ht htt htT (hsub halpha) p.1 p.2).symm
    rw [hduh] at hftc
    rw [sobolevNormQ_zero_eq_eLpNorm hftc.1.aestronglyMeasurable]
    exact ENNReal.toReal_mono (hGfin alpha halpha) hftc.2
  calc xscatNorm N (fun alpha => mixedCoeffUncurry ((D0.S eps).a t' alpha) -
          mixedCoeffUncurry ((D0.S eps).a t alpha))
      ≤ ∑ alpha ∈ multiIndexLeDeg d N, (∫⁻ tau in Set.Ioc t t', G alpha tau).toReal :=
        Finset.sum_le_sum key
    _ = (∑ alpha ∈ multiIndexLeDeg d N, ∫⁻ tau in Set.Ioc t t', G alpha tau).toReal :=
        (ENNReal.toReal_sum hGfin).symm
    _ ≤ (∫⁻ tau in Set.Ioc t t', ∑ alpha ∈ multiIndexLeDeg d N, G alpha tau).toReal :=
        ENNReal.toReal_mono hlintSum
          (sum_lintegral_le_lintegral_sum (multiIndexLeDeg d N) G)
    _ ≤ (∫⁻ tau in Set.Ioc t t', ENNReal.ofReal (C1 * mfun tau)).toReal :=
        ENNReal.toReal_mono hlintMaj (setLIntegral_mono' measurableSet_Ioc hGsum)
    _ = C1 * ∫ tau in Set.Ioc t t', mfun tau := by
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hmInt.const_mul C1) hmnn,
          ENNReal.toReal_ofReal (integral_nonneg_of_ae hmnn), integral_const_mul]
    _ = retainedRhsConst d N * (retainedSobNorm N 1 (D0.S eps).f0 + BE) *
          ∫ tau in Set.Ioc t t', (1 + tau) * retainedFieldMass
            (fieldCoeff eps D0.W ((D0.S eps).a tau 0) tau) := by
        rw [hC1def, hmdef]

end

end LandauDamping.Limit
