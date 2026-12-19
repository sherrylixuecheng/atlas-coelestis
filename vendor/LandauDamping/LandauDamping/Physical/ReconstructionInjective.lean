import AnalysisBase.HarmonicAnalysis.FourierPlancherelL1L2
import LandauDamping.Physical.Inversion
import LandauDamping.Physical.SourceMassMode
import LandauDamping.Book.Independent.SourceReconstruction

/-! # Injectivity and source-normalized reconstruction conventions -/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis
open scoped FourierTransform RealInnerProductSpace

noncomputable section

variable {d : ℕ}

namespace Limit

/-- A mixed Gevrey fibre belongs to `L²`; exponential pointwise decay supplies both its
`L¹` mass and a uniform bound. -/
theorem HasMixedGevreyDecay.memLp_two_fiber {b : MixedCoeffField d d} {C lam s : ℝ}
    (h : HasMixedGevreyDecay b C lam s) (k : LatticeVec d) : MemLp (b k) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (h.fiber_meas k)]
  have hbound : ∀ eta : EuclideanSpace ℝ (Fin d), ‖b k eta‖ ≤ C := by
    intro eta
    calc
      ‖b k eta‖ ≤ C * Real.exp (-(lam * mixedBracket k eta ^ s)) := h.norm_le k eta
      _ ≤ C := by
        have he : Real.exp (-(lam * mixedBracket k eta ^ s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg h.lam_pos.le (mixedBracket_rpow_nonneg s k eta))
        nlinarith [h.const_nonneg, norm_nonneg (b k eta)]
  have hint := h.integrable_fiber_zero k
  refine Integrable.mono' (hint.const_mul C) ((h.fiber_meas k).norm.pow 2) ?_
  filter_upwards with eta
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  nlinarith [hbound eta, norm_nonneg (b k eta)]

/-- Equality of source-normalized velocity syntheses determines `L¹ ∩ L²` frequency profiles
almost everywhere. -/
theorem velocitySynthesis_ae_eq_of_integrable_memLp
    {b c : EuclideanSpace ℝ (Fin d) → ℂ}
    (hb1 : Integrable b) (hc1 : Integrable c) (hb2 : MemLp b 2) (hc2 : MemLp c 2)
    (heq : ∀ v, velocitySynthesis b v = velocitySynthesis c v) : b =ᵐ[volume] c := by
  have hnu : (velocitySynthesisNormalization d : ℂ) ≠ 0 := by
    exact_mod_cast (velocitySynthesisNormalization_pos d).ne'
  have hfourier : ∀ w : EuclideanSpace ℝ (Fin d), 𝓕 b w = 𝓕 c w := by
    intro w
    have hw := heq ((synthesisDilation : ℝ) • w)
    rw [velocitySynthesis_dilation, velocitySynthesis_dilation] at hw
    exact mul_left_cancel₀ hnu hw
  have hbFourier := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hb1 hb2
  have hcFourier := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hc1 hc2
  have htrans : (𝓕 (hb2.toLp b) : Lp ℂ 2 volume) = (𝓕 (hc2.toLp c) : Lp ℂ 2 volume) := by
    apply Lp.ext
    exact Filter.EventuallyEq.trans hbFourier
      (Filter.EventuallyEq.trans (Filter.Eventually.of_forall hfourier) hcFourier.symm)
  have hlp : hb2.toLp b = hc2.toLp c :=
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective htrans
  have hcoe : (hb2.toLp b : EuclideanSpace ℝ (Fin d) → ℂ) = hc2.toLp c :=
    congrArg (fun q : Lp ℂ 2 volume => (q : EuclideanSpace ℝ (Fin d) → ℂ)) hlp
  exact Filter.EventuallyEq.trans hb2.coeFn_toLp.symm
    (Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun x => congrFun hcoe x)
      hc2.coeFn_toLp)

/-- Equality of source-normalized velocity syntheses determines continuous `L¹ ∩ L²`
frequency profiles. -/
theorem velocitySynthesis_injective_of_integrable_memLp
    {b c : EuclideanSpace ℝ (Fin d) → ℂ} (hb : Continuous b) (hc : Continuous c)
    (hb1 : Integrable b) (hc1 : Integrable c) (hb2 : MemLp b 2) (hc2 : MemLp c 2)
    (heq : ∀ v, velocitySynthesis b v = velocitySynthesis c v) : b = c := by
  exact (hb.ae_eq_iff_eq (μ := volume) hc).mp
    (velocitySynthesis_ae_eq_of_integrable_memLp hb1 hc1 hb2 hc2 heq)

/-- Extracting one position Fourier mode from a Gevrey reconstruction returns precisely that
mode's velocity synthesis; the spatial normalization cancels completely. -/
theorem boxCoeff_profileReconstruction {b : MixedCoeffField d d} {C lam s : ℝ}
    (hb : HasMixedGevreyDecay b C lam s) (k : LatticeVec d)
    (v : EuclideanSpace ℝ (Fin d)) :
    boxCoeff (fun x : X d => profileReconstruction b x v) k = velocitySynthesis (b k) v := by
  classical
  have hs : Summable (fun l : LatticeVec d => ‖velocitySynthesis (b l) v‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun l => norm_velocitySynthesis_le _ _) ?_
    exact (hb.summable_fiberMass 0).mul_left (velocitySynthesisNormalization d) |>.congr
      (fun l => by rw [hb.integral_norm_fiber l])
  have hcont : ∀ l : LatticeVec d, Continuous (fun x : X d =>
      velocitySynthesis (b l) v * fourierMode l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) := by
    intro l
    exact ((continuous_const.mul (fourierMode_contDiff l).continuous).mul (by fun_prop))
  have hmassEq : (volume : Measure (X d)) (CylinderFourier.Internal.TorusBox.sourceBox d) =
      ENNReal.ofReal ((2 * Real.pi) ^ d) := by
    have hbmass := CylinderFourier.Internal.TorusBox.boxMeasure_univ d
    rwa [CylinderFourier.Internal.TorusBox.boxMeasure, Measure.restrict_apply_univ] at hbmass
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, hmassEq]
    exact ENNReal.ofReal_lt_top
  have hchar : ∀ x : X d,
      ‖Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    simp
  have hFint : ∀ l : LatticeVec d, IntegrableOn (fun x : X d =>
      velocitySynthesis (b l) v * fourierMode l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))))
      (CylinderFourier.Internal.TorusBox.sourceBox d) := by
    intro l
    refine Integrable.mono' (integrable_const
      (‖velocitySynthesis (b l) v‖ * fourierModeNormalization d))
      (hcont l).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, norm_mul, norm_fourierMode, hchar, mul_one]
  have hsumInt : Summable (fun l : LatticeVec d =>
      ∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖velocitySynthesis (b l) v * fourierMode l x *
          Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))‖) := by
    refine hs.mul_left ((2 * Real.pi) ^ d * fourierModeNormalization d) |>.congr fun l => ?_
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, norm_mul, norm_fourierMode, hchar, mul_one]), integral_const,
      measureReal_restrict_apply_univ, measureReal_def, hmassEq,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  rw [boxCoeff_def]
  simp_rw [hb.profileReconstruction_eq_tsum]
  have hdistrib : (fun x : X d =>
      (∑' l : LatticeVec d, velocitySynthesis (b l) v * fourierMode l x) *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) =
      fun x => ∑' l : LatticeVec d, velocitySynthesis (b l) v * fourierMode l x *
        Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ))) := by
    funext x
    rw [tsum_mul_right]
  rw [hdistrib]
  rw [← integral_tsum_of_summable_integral_norm hFint hsumInt, ← tsum_mul_left]
  have hterm : ∀ l : LatticeVec d,
      (fourierModeNormalization d : ℂ)⁻¹ * ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) *
        (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d,
          velocitySynthesis (b l) v * fourierMode l x *
            Complex.exp (-(Complex.I * ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)))) =
        velocitySynthesis (b l) v * (if k = l then 1 else 0) := by
    intro l
    have hdef := boxCoeff_def (fun x : X d => velocitySynthesis (b l) v * fourierMode l x) k
    rw [boxCoeff_const_mul, boxCoeff_fourierMode] at hdef
    exact hdef.symm
  rw [tsum_congr hterm, tsum_eq_single k (fun l hl => by
    rw [if_neg (Ne.symm hl), mul_zero]), if_pos rfl, mul_one]

/-- The full mixed reconstruction is injective on the joint Gevrey decay class. -/
theorem profileReconstruction_injective
    {b c : MixedCoeffField d d} {B C lam mu s r : ℝ}
    (hb : HasMixedGevreyDecay b B lam s) (hc : HasMixedGevreyDecay c C mu r)
    (heq : ∀ x v, profileReconstruction b x v = profileReconstruction c x v) : b = c := by
  funext k
  apply velocitySynthesis_injective_of_integrable_memLp (hb.fiber_cont k) (hc.fiber_cont k)
    (hb.integrable_fiber_fun k) (hc.integrable_fiber_fun k)
    (hb.memLp_two_fiber k) (hc.memLp_two_fiber k)
  intro v
  rw [← boxCoeff_profileReconstruction hb k v, ← boxCoeff_profileReconstruction hc k v]
  congr 1
  funext x
  exact heq x v

end Limit

namespace IndepMV

/-- The independent mixed-synthesis formula is exactly the source-normalized reconstruction. -/
theorem isMixedSynthesis_iff_profileReconstruction
    {a : MixedCoeffField d d} {C lam s : ℝ} (ha : Limit.HasMixedGevreyDecay a C lam s)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsMixedSynthesis a u ↔ ∀ x v, u x v =
      (fourierModeNormalization d : ℂ)⁻¹ * Limit.profileReconstruction a x v := by
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 :=
    Limit.fourierModeNormalization_ne_zero_complex d
  have hconv : ∀ x v, (fourierModeNormalization d : ℂ)⁻¹ *
      Limit.profileReconstruction a x v = ∑' k : LatticeVec d,
        (((((2 * Real.pi) ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
          ∫ eta, a k eta * velChar eta v) * posChar k x := by
    intro x v
    rw [ha.profileReconstruction_eq_tsum, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Limit.velocitySynthesis_def, IndepMV.fourierMode_eq_normalization_posChar]
    simp_rw [show ∀ eta, Limit.velocityMode eta v = velChar eta v from fun _ => rfl]
    simp only [Limit.velocitySynthesisNormalization]
    field_simp
  constructor <;> intro h x v
  · rw [h x v, hconv x v]
  · rw [h x v, hconv x v]

/-- Zero source mass is equivalent to vanishing of the single total-mass coefficient. -/
theorem hasZeroTotalMass_iff_zero_coeff
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (Function.uncurry u) (Limit.physProdMeasure d)) :
    HasZeroTotalMass u ↔ Limit.physCoeff u 0 0 = 0 := by
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 :=
    Limit.fourierModeNormalization_ne_zero_complex d
  have hpow : (((((2 * Real.pi) ^ d : ℝ) : ℂ))) ≠ 0 := by
    exact_mod_cast (show (2 * Real.pi : ℝ) ^ d ≠ 0 by positivity)
  have hbox : ((((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero hpow
  constructor
  · intro hz
    have hm : sourceTotalMass u = 0 := (sourceTotalMass_eq_zero_iff u).mp hz
    have he := fourierModeNormalization_mul_physCoeff_zero hu
    rw [hm, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hnu
  · intro hz
    apply (sourceTotalMass_eq_zero_iff u).mpr
    have he := fourierModeNormalization_mul_physCoeff_zero hu
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hbox

end IndepMV

end
end LandauDamping
