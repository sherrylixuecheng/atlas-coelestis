import LandauDamping.Limit.EquilibriumBridge.QuantitativeBounds
import LandauDamping.Limit.EquilibriumBridge.SchwartzDatum
import LandauDamping.Limit.GlobalData.Background
import LandauDamping.Limit.RetainedIncrement.Norm

/-! # Quantitative bounds for the equilibrium norm wrappers -/

namespace LandauDamping
namespace Limit

open Background CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The scalar cost for a retained bare Sobolev norm. -/
def retainedSobNormAbsorbConst (q lam0 : ℝ) : ℝ :=
  analyticSobolevAbsorbConst q 0 lam0

/-- The scalar cost for the low norm. -/
def xlowNormAbsorbConst (q lam0 : ℝ) : ℝ :=
  analyticSobolevAbsorbConst q 0 lam0

/-- The scalar cost for the intermediate norm. -/
def xmidNormAbsorbConst (q0 lam0 : ℝ) (d : ℕ) : ℝ :=
  analyticSobolevAbsorbConst (pmidOf q0 d) 0 lam0

/-- The scalar cost for the equilibrium `ThetaZero` budget. -/
def bgThetaZeroAbsorbConst (P : LDParameters d) (lam0 : ℝ) : ℝ :=
  analyticSobolevAbsorbConst (P.sigma + 2) P.lam1 lam0

theorem retainedSobNormAbsorbConst_nonneg {q lam0 : ℝ} (hq : 0 ≤ q) (hlam0 : 0 ≤ lam0) :
    0 ≤ retainedSobNormAbsorbConst q lam0 := by
  exact analyticSobolevAbsorbConst_nonneg hq (by simpa using hlam0)

theorem xlowNormAbsorbConst_nonneg {q lam0 : ℝ} (hq : 0 ≤ q) (hlam0 : 0 ≤ lam0) :
    0 ≤ xlowNormAbsorbConst q lam0 :=
  retainedSobNormAbsorbConst_nonneg hq hlam0

theorem xmidNormAbsorbConst_nonneg {q0 lam0 : ℝ} (hq0 : 0 ≤ q0) (hlam0 : 0 ≤ lam0) :
    0 ≤ xmidNormAbsorbConst q0 lam0 d := by
  exact analyticSobolevAbsorbConst_nonneg (pmidOf_nonneg hq0) (by simpa using hlam0)

theorem bgThetaZeroAbsorbConst_nonneg (P : LDParameters d) {lam0 : ℝ}
    (hgap : P.lam1 ≤ lam0) : 0 ≤ bgThetaZeroAbsorbConst P lam0 := by
  exact analyticSobolevAbsorbConst_nonneg (by
    have hb := P.hb
    have hs := P.hsigma
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith) hgap

theorem integrable_sobolevWeight_sq_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 q : ℝ}
    (hq : 0 ≤ q) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d M0) :
    Integrable fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by
  have hmajor := integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl
    (contDiff_schwartzProfile f0) (hfin alpha (mem_multiIndexLeDeg.mp halpha))
  have hmajor' : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖eta‖) *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
    simpa [analyticMomentFamilyOfSchwartz] using hmajor
  have hmeas : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) :=
    (((measurable_sobolevGevreyWeight q 0 0 0).aestronglyMeasurable.mul
      (measurable_analyticMomentFamilyOfSchwartz f0 alpha 0).aestronglyMeasurable.norm).pow 2)
  refine (hmajor'.const_mul (analyticSobolevAbsorbConst q 0 lam0 ^ 2)).mono' hmeas ?_
  filter_upwards with eta
  have hw := sobolevGevreyWeight_zero_le_exp_norm (d := d) (s := 0) hq le_rfl
    (by norm_num) hlam0 eta
  have hn : 0 ≤ ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖ := norm_nonneg _
  have hbase : 0 ≤ sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
      ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) hn
  have hstep := mul_le_mul_of_nonneg_right hw hn
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hbase]
  calc
    (sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2
        ≤ (analyticSobolevAbsorbConst q 0 lam0 *
          (Real.exp (lam0 * ‖eta‖) *
            ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖)) ^ 2 := by
          simpa [mul_assoc] using pow_le_pow_left₀ hbase hstep 2
    _ = analyticSobolevAbsorbConst q 0 lam0 ^ 2 *
        (Real.exp (lam0 * ‖eta‖) *
          ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by ring

/-- At the homogeneous Schwartz family, the internal Sobolev norm is exactly its zero-mode
real square integral.  The analytic majorant supplies finiteness before `ENNReal.toReal` is used. -/
theorem sobolevNormQ_analyticMomentFamilyOfSchwartz_eq_integral
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ} {lam0 q : ℝ}
    (hq : 0 ≤ q) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d M0) :
    sobolevNormQ q (mixedCoeffUncurry (analyticMomentFamilyOfSchwartz f0 alpha)) =
      Real.sqrt (∫ eta, (sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
  have hint := integrable_sobolevWeight_sq_analyticMomentFamilyOfSchwartz f0 hq hlam0 hfin halpha
  rw [sobolevNormQ, weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k eta => (sobolevWeight_pos q k eta).le)]
  rw [tsum_eq_single (0 : LatticeVec d)]
  · have heq : ∀ eta : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevWeight q (0 : LatticeVec d) eta ^ 2 *
          ‖mixedCoeffUncurry (analyticMomentFamilyOfSchwartz f0 alpha) (0, eta)‖ ^ 2) =
        ENNReal.ofReal ((sobolevGevreyWeight q 0 0 (0 : LatticeVec d) eta *
          ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
      intro eta
      rw [sobolevGevreyWeight_zero_zero]
      apply congrArg ENNReal.ofReal
      simp only [mixedCoeffUncurry]
      ring
    rw [lintegral_congr heq]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  · intro k hk
    have hk0 : k ≠ (0 : LatticeVec d) := by simpa [eq_comm] using hk
    simp [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_of_ne _ _ hk0]

theorem integrable_sobolevGevreyWeight_sq_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    {lam0 r mu s : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hs1 : s ≤ 1)
    (hgap : mu < lam0) (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d M0) :
    Integrable fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu s (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by
  have hmajor := integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl
    (contDiff_schwartzProfile f0) (hfin alpha (mem_multiIndexLeDeg.mp halpha))
  have hmajor' : Integrable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖eta‖) *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
    simpa [analyticMomentFamilyOfSchwartz] using hmajor
  have hmeas : AEStronglyMeasurable (fun eta : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight r mu s (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) :=
    (((measurable_sobolevGevreyWeight r mu s 0).aestronglyMeasurable.mul
      (measurable_analyticMomentFamilyOfSchwartz f0 alpha 0).aestronglyMeasurable.norm).pow 2)
  let C := analyticSobolevAbsorbConst r mu lam0
  refine (hmajor'.const_mul (C ^ 2)).mono' hmeas ?_
  filter_upwards with eta
  have hw := sobolevGevreyWeight_zero_le_exp_norm (d := d) hr hmu hs1 hgap eta
  have hn : 0 ≤ ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖ := norm_nonneg _
  have hbase : 0 ≤ sobolevGevreyWeight r mu s (0 : LatticeVec d) eta *
      ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖ :=
    mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) hn
  have hstep := mul_le_mul_of_nonneg_right hw hn
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hbase]
  calc
    (sobolevGevreyWeight r mu s (0 : LatticeVec d) eta *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2
        ≤ (C * (Real.exp (lam0 * ‖eta‖) *
          ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖)) ^ 2 := by
            simpa [C, mul_assoc] using pow_le_pow_left₀ hbase hstep 2
    _ = C ^ 2 * (Real.exp (lam0 * ‖eta‖) *
          ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by ring

theorem sqrt_thetaZeroSq_analyticMomentFamilyOfSchwartz_eq_integral
    (P : LDParameters d) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    {lam0 : ℝ} (hlam1 : P.lam1 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0))
    {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d M0) :
    Real.sqrt (thetaZeroSq P.sigma P.lam1 P.s
      (equilibriumFibre (analyticMomentFamilyOfSchwartz f0) alpha)).toReal =
    Real.sqrt (∫ eta, (sobolevGevreyWeight (P.sigma + 2) P.lam1 P.s
      (0 : LatticeVec d) eta * ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
  have hr : 0 ≤ P.sigma + 2 := by
    have hb := P.hb
    have hs := P.hsigma
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hint := integrable_sobolevGevreyWeight_sq_analyticMomentFamilyOfSchwartz f0 hr
    (P.hlam2.trans P.hlam2inf |>.trans P.hlaminf1).le (P.hs.trans_le P.hsstar).le
    hlam1 hfin halpha
  rw [thetaZeroSq]
  have heq : (∫⁻ eta : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.exp (2 * P.lam1 * jbr eta ^ P.s) *
        jbr eta ^ (2 * P.sigma + 4) *
          ‖equilibriumFibre (analyticMomentFamilyOfSchwartz f0) alpha eta‖ ^ 2)) =
      ∫⁻ eta : EuclideanSpace ℝ (Fin d), ENNReal.ofReal
        ((sobolevGevreyWeight (P.sigma + 2) P.lam1 P.s (0 : LatticeVec d) eta *
          ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) := by
    apply lintegral_congr
    intro eta
    apply congrArg ENNReal.ofReal
    simp only [equilibriumFibre, sobolevGevreyWeight, Background.mixedBracket_zero_eq_jbr]
    have hj : 0 < jbr eta := jbr_pos eta
    have hp : (jbr eta ^ (P.sigma + 2)) ^ (2 : ℕ) =
        jbr eta ^ (2 * P.sigma + 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]
      congr 1
      ring
    have he : Real.exp (P.lam1 * jbr eta ^ P.s) ^ (2 : ℕ) =
        Real.exp (2 * P.lam1 * jbr eta ^ P.s) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [mul_pow, mul_pow, hp, he]
    ring
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

/-- The retained Sobolev sum is controlled by the displayed physical analytic moment sum. -/
theorem retainedSobNorm_analyticMomentFamilyOfSchwartz_le
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {N M0 : ℕ} (hNM : N ≤ M0)
    {q lam0 : ℝ} (hq : 0 ≤ q) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    retainedSobNorm N q (analyticMomentFamilyOfSchwartz f0) ≤
      retainedSobNormAbsorbConst q lam0 *
        physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := by
  have hint : ∀ alpha ∈ multiIndexLeDeg d M0, Integrable fun eta =>
      (Real.exp (lam0 * ‖eta‖) *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by
    intro alpha halpha
    simpa [analyticMomentFamilyOfSchwartz] using
      (integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl
        (contDiff_schwartzProfile f0) (hfin alpha (mem_multiIndexLeDeg.mp halpha)))
  calc
    retainedSobNorm N q (analyticMomentFamilyOfSchwartz f0)
        = analyticWeightedMomentSum N q 0 0 (analyticMomentFamilyOfSchwartz f0) := by
          rw [retainedSobNorm, analyticWeightedMomentSum]
          apply Finset.sum_congr rfl
          intro alpha halpha
          exact sobolevNormQ_analyticMomentFamilyOfSchwartz_eq_integral f0 hq hlam0 hfin
            (mem_multiIndexLeDeg.mpr
              ((mem_multiIndexLeDeg.mp halpha).trans hNM))
    _ ≤ analyticSobolevAbsorbConst q 0 lam0 *
          physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) :=
      analyticWeightedMomentSum_le_physicalMomentSum hNM hq le_rfl (by norm_num) hlam0 _ hint
    _ = retainedSobNormAbsorbConst q lam0 *
          physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := rfl

/-- The low norm of the equilibrium family is controlled by the displayed physical sum. -/
theorem xlowNorm_analyticMomentFamilyOfSchwartz_le
    (P : LDParameters d) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    (hm : Nat.floor P.m ≤ M0) {q lam0 : ℝ} (hq : 0 ≤ q) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    xlowNorm P q (fun alpha => mixedCoeffUncurry (analyticMomentFamilyOfSchwartz f0 alpha)) ≤
      xlowNormAbsorbConst q lam0 *
        physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := by
  simpa only [xlowNorm, retainedSobNorm, xlowNormAbsorbConst, retainedSobNormAbsorbConst] using
    retainedSobNorm_analyticMomentFamilyOfSchwartz_le f0 hm hq hlam0 hfin

/-- The intermediate norm of the equilibrium family is controlled by the displayed physical sum. -/
theorem xmidNorm_analyticMomentFamilyOfSchwartz_le
    (P : LDParameters d) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    (hm : Nat.floor P.m ≤ M0) {q0 lam0 : ℝ} (hq0 : 0 ≤ q0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    xmidNorm P q0 (fun alpha => mixedCoeffUncurry (analyticMomentFamilyOfSchwartz f0 alpha)) ≤
      xmidNormAbsorbConst q0 lam0 d *
        physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := by
  simpa [xmidNorm, xmidNormAbsorbConst, xlowNormAbsorbConst] using
    xlowNorm_analyticMomentFamilyOfSchwartz_le P f0 hm (pmidOf_nonneg hq0) hlam0 hfin

/-- The equilibrium maximum budget is controlled by the same displayed physical sum. -/
theorem bgThetaZero_analyticMomentFamilyOfSchwartz_le
    (P : LDParameters d) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {M0 : ℕ}
    (hm : Nat.floor P.m ≤ M0) {lam0 : ℝ} (hlam1 : P.lam1 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile f0)) :
    bgThetaZero P (analyticMomentFamilyOfSchwartz f0) ≤
      bgThetaZeroAbsorbConst P lam0 *
        physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := by
  have hr : 0 ≤ P.sigma + 2 := by
    have hb := P.hb
    have hs := P.hsigma
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hmu : 0 ≤ P.lam1 :=
    (P.hlam2.trans P.hlam2inf |>.trans P.hlaminf1).le
  have hs1 : P.s ≤ 1 := (P.hs.trans_le P.hsstar).le
  rw [bgThetaZero, ThetaZero]
  refine Finset.sup'_le
    ⟨(0 : Fin d → ℕ), by simp [mem_multiIndexLeDeg]⟩ _ ?_
  intro alpha halpha
  have halphaM : alpha ∈ multiIndexLeDeg d M0 :=
    mem_multiIndexLeDeg.mpr ((mem_multiIndexLeDeg.mp halpha).trans hm)
  rw [sqrt_thetaZeroSq_analyticMomentFamilyOfSchwartz_eq_integral P f0 hlam1 hfin halphaM]
  have hint : Integrable fun eta : EuclideanSpace ℝ (Fin d) =>
      (Real.exp (lam0 * ‖eta‖) *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2 := by
    simpa [analyticMomentFamilyOfSchwartz] using
      (integrable_analyticWeight_sq_momentFamilyOfProfile le_rfl
        (contDiff_schwartzProfile f0) (hfin alpha (mem_multiIndexLeDeg.mp halphaM)))
  calc
    Real.sqrt (∫ eta, (sobolevGevreyWeight (P.sigma + 2) P.lam1 P.s
        (0 : LatticeVec d) eta * ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2)
        ≤ analyticSobolevAbsorbConst (P.sigma + 2) P.lam1 lam0 *
          Real.sqrt (∫ eta, (Real.exp (lam0 * ‖eta‖) *
            ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖) ^ 2) :=
      sqrt_integral_sobolevGevreyWeight_le hr hmu hs1 hlam1 hint
    _ ≤ analyticSobolevAbsorbConst (P.sigma + 2) P.lam1 lam0 *
          physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := by
      exact mul_le_mul_of_nonneg_left
        (sqrt_integral_le_physicalMomentSum M0 lam0
          (analyticMomentFamilyOfSchwartz f0) halphaM)
        (analyticSobolevAbsorbConst_nonneg hr hlam1.le)
    _ = bgThetaZeroAbsorbConst P lam0 *
          physicalMomentSum M0 lam0 (analyticMomentFamilyOfSchwartz f0) := rfl

end
end Limit
end LandauDamping
