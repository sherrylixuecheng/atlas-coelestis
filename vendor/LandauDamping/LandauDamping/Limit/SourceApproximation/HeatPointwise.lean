import LandauDamping.Limit.SourceApproximation.CutoffBound
import LandauDamping.Book.Independent.SourceLp
import LandauDamping.Base.FieldTrace.FiberSobolev.HeatConv
import LandauDamping.Limit.SourceApproximation.HeatStrongConvergence
import LandauDamping.Book.IndependentComparator
import LandauDamping.Limit.EpsilonLimit.ClassicalReconstruction.Decay
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.GevreyConvolution

namespace LandauDamping.Limit
open CylinderFourier FieldTrace MeasureTheory
noncomputable section
variable {d : ℕ}

/-- The heat kernel after transporting a Gevrey weight through velocity convolution. -/
def heatPointwiseKernel (eps mu s : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  thetaepsHeat eps z * Real.exp (mu * mixedBracket (0 : Fin d → ℤ) z ^ s)

/-- The transported heat kernel is square-integrable for every sub-Gaussian Gevrey order. -/
theorem memLp_heatPointwiseKernel {eps mu s : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hmu : 0 ≤ mu) (hs0 : 0 < s) (hs1 : s < 1) :
    MemLp (heatPointwiseKernel (d := d) eps mu s) 2 volume := by
  have hi := integrable_thetaepsHeat_mul_gevrey (n := d) heps0 heps1
    (r := 0) (mu := 2 * mu) (p := s) (by norm_num) (by positivity) hs0 (by linarith)
  simp only [Real.rpow_zero, mul_one] at hi
  have hc : Continuous (heatPointwiseKernel (d := d) eps mu s) := by
    unfold heatPointwiseKernel
    simp_rw [mixedBracket_zero]
    have ht : Continuous (fun z : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps z) := by
      unfold thetaepsHeat
      fun_prop
    exact ht.mul (Real.continuous_exp.comp ((continuous_jbr_rpow s).const_mul mu))
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  refine ⟨hc.aestronglyMeasurable.norm.pow 2, ?_⟩
  have hpref : 0 ≤ (4 * Real.pi * eps ^ 2) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hmaj := hi.const_mul ((4 * Real.pi * eps ^ 2) ^ (-(d : ℝ) / 2))
  refine hmaj.hasFiniteIntegral.mono ?_
  filter_upwards with z
  have hk : 0 ≤ heatPointwiseKernel (d := d) eps mu s z := by
    exact mul_nonneg (thetaepsHeat_nonneg heps0 z) (Real.exp_pos _).le
  have hright : 0 ≤ (4 * Real.pi * eps ^ 2) ^ (-(d : ℝ) / 2) *
      (thetaepsHeat eps z * Real.exp (2 * mu * jbr z ^ s)) :=
    mul_nonneg hpref (mul_nonneg (thetaepsHeat_nonneg heps0 z) (Real.exp_pos _).le)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hright]
  have he : Real.exp (mu * jbr z ^ s) ^ 2 =
      Real.exp (2 * mu * jbr z ^ s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  unfold heatPointwiseKernel
  rw [mixedBracket_zero]
  rw [Real.norm_of_nonneg
    (mul_nonneg (thetaepsHeat_nonneg heps0 z) (Real.exp_pos _).le)]
  rw [mul_pow, he, thetaepsHeat_def]
  ring_nf
  gcongr
  have he0 : 0 ≤ Real.exp (‖z‖ ^ 2 * eps⁻¹ ^ 2 * (-1 / 4)) := (Real.exp_pos _).le
  have he1 : Real.exp (‖z‖ ^ 2 * eps⁻¹ ^ 2 * (-1 / 4)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  nlinarith

/-- Heat convolution has a continuous velocity-frequency representative on mixed `L²` data. -/
theorem continuous_heatConvolution_of_mixedCoeffL2 {eps : ℝ} (heps : 0 < eps)
    (b : MixedCoeffField d d)
    (hmeas : ∀ k : Fin d → ℤ, AEStronglyMeasurable (b k) volume)
    (hb : MixedCoeffL2 b) (k : Fin d → ℤ) :
    Continuous (heatConvolution eps (b k)) := by
  have hc := continuous_convHeat heps b hmeas hb k
  rw [show heatConvolution eps (b k) = fun eta =>
      ∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * b k xi by
    funext eta
    simpa [heatConvolution] using (integral_sub_left_eq_self
      (fun xi => (thetaepsHeat eps xi : ℂ) * b k (eta - xi)) volume eta).symm]
  exact hc

end
end LandauDamping.Limit

namespace LandauDamping.IndepMV

open CylinderFourier FieldTrace MeasureTheory
open LandauDamping.Limit

noncomputable section

variable {d : ℕ}

/-- Heat convolution turns finite mixed Gevrey `L²` data into pointwise mixed Gevrey decay. -/
theorem FiniteGevreyCoeff.hasMixedGevreyDecay_heatConvolution
    {eps lam s : ℝ} {b : MixedCoeffField d d}
    (h : FiniteGevreyCoeff lam s b) (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hlam : 0 < lam) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, HasMixedGevreyDecay
      (fun k => heatConvolution eps (b k)) C lam s := by
  let B : MixedCoeffField d d := fun k eta =>
    ((gevWeight lam s k eta : ℝ) : ℂ) * b k eta
  have hBmeas : ∀ k : Fin d → ℤ, AEStronglyMeasurable (B k) volume := by
    intro k
    have hw : Measurable (fun eta => gevWeight lam s k eta) := by
      simp_rw [gevWeight_eq_sobolevGevreyWeight]
      exact measurable_sobolevGevreyWeight 0 lam s k
    exact ((Complex.continuous_ofReal.measurable.comp hw).aestronglyMeasurable).mul
      (Measure.ae_count_iff.mp h.1.prodMk_left k)
  have hBL2 : MixedCoeffL2 B := by
    rw [MixedCoeffL2, mixedCoeffSquare_eq_tsum_lintegral]
    have hw : Measurable (fun p : CoeffIndex d d => gevWeight lam s p.1 p.2) := by
      simp_rw [gevWeight_eq_sobolevGevreyWeight]
      exact measurable_weight_uncurry (measurable_sobolevGevreyWeight 0 lam s)
    have hBm : AEStronglyMeasurable (fun p : CoeffIndex d d =>
        gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) (Measure.count.prod volume) :=
      hw.aestronglyMeasurable.mul h.1.norm
    have hm : AEMeasurable (fun p : CoeffIndex d d =>
        ENNReal.ofReal ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2))
        (Measure.count.prod volume) := ((hBm.pow 2).aemeasurable).ennreal_ofReal
    calc
      _ = ∑' k, ∫⁻ eta, ENNReal.ofReal
          ((gevWeight lam s k eta * ‖b k eta‖) ^ 2) := by
        apply tsum_congr
        intro k
        apply lintegral_congr
        intro eta
        simp only [mixedCoeffSquareIntegrand, B]
        rw [← ofReal_norm_eq_enorm, norm_mul,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gevWeight_pos lam s _ _).le, mul_pow,
          ENNReal.ofReal_mul (gevWeight_pos _ _ _ _).le]
        rw [ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_pow (gevWeight_pos _ _ _ _).le,
          ENNReal.ofReal_pow (norm_nonneg _), mul_pow]
      _ = ∫⁻ p, ENNReal.ofReal
          ((gevWeight lam s p.1 p.2 * ‖b p.1 p.2‖) ^ 2)
          ∂(Measure.count.prod volume) := (lintegral_coeffMeasure_eq_tsum_lintegral hm).symm
      _ < ⊤ := lt_top_iff_ne_top.mpr h.2
  let K : EuclideanSpace ℝ (Fin d) → ℝ := heatPointwiseKernel eps lam s
  have hK2 : MemLp K 2 volume :=
    memLp_heatPointwiseKernel heps0 heps1 hlam.le hs0 hs1
  let C : ℝ := Real.sqrt (∫ z, ‖K z‖ ^ 2) * mixedL2Norm B
  have hbL2 : MixedCoeffL2 b := by
    rw [MixedCoeffL2] at hBL2 ⊢
    refine lt_of_le_of_lt ?_ hBL2
    rw [mixedCoeffSquare_eq_tsum_lintegral, mixedCoeffSquare_eq_tsum_lintegral]
    apply ENNReal.tsum_le_tsum
    intro k
    refine lintegral_mono fun eta => ?_
    simp only [mixedCoeffSquareIntegrand, B, eNorm_mul]
    have hw : (1 : ENNReal) ≤ ‖((gevWeight lam s k eta : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gevWeight_pos _ _ _ _).le]
      rw [gevWeight]
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_exp (mul_nonneg hlam.le
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    calc
      ‖b k eta‖ₑ ^ 2 = (1 * ‖b k eta‖ₑ) ^ 2 := by rw [one_mul]
      _ ≤ (‖((gevWeight lam s k eta : ℝ) : ℂ)‖ₑ * ‖b k eta‖ₑ) ^ 2 :=
        pow_le_pow_left' (mul_le_mul' hw le_rfl) 2
  refine ⟨C, ?_⟩
  refine ⟨hlam, hs0, ?_, ?_⟩
  · intro k
    exact continuous_heatConvolution_of_mixedCoeffL2 heps0 b
      (fun ell => Measure.ae_count_iff.mp h.1.prodMk_left ell)
      hbL2
      k
  · intro k eta
    have hBk : MemLp (B k) 2 volume := memLp_fiber B hBL2 k (hBmeas k)
    have hKshift : MemLp (fun xi => K (eta - xi)) 2 volume :=
      hK2.comp_measurePreserving (volume.measurePreserving_sub_left eta)
    have htransport : ∀ xi,
        gevWeight lam s k eta * thetaepsHeat eps (eta - xi) * ‖b k xi‖ ≤
          K (eta - xi) * ‖B k xi‖ := by
      intro xi
      have hw : gevWeight lam s k eta ≤ gevWeight lam s k xi *
          Real.exp (lam * mixedBracket (0 : Fin d → ℤ) (eta - xi) ^ s) := by
        simpa only [← gevWeight_eq_sobolevGevreyWeight, sub_sub_cancel] using
          (sobolevGevreyWeight_zero_transport_velocity hlam.le hs0.le hs1.le k eta
            (eta - xi))
      dsimp [K, heatPointwiseKernel, B]
      rw [mixedBracket_zero] at hw
      rw [mixedBracket_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gevWeight_pos _ _ _ _).le]
      calc
        _ = (thetaepsHeat eps (eta - xi) * ‖b k xi‖) * gevWeight lam s k eta := by ring
        _ ≤ (thetaepsHeat eps (eta - xi) * ‖b k xi‖) *
            (gevWeight lam s k xi * Real.exp (lam * jbr (eta - xi) ^ s)) :=
          mul_le_mul_of_nonneg_left hw
            (mul_nonneg (thetaepsHeat_nonneg heps0 _) (norm_nonneg _))
        _ = _ := by ring
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) Real.HolderConjugate.two_two
      (f := fun xi => K (eta - xi)) (g := fun xi => ‖B k xi‖)
      (Filter.Eventually.of_forall fun xi => by
        dsimp [K, heatPointwiseKernel]
        exact mul_nonneg (thetaepsHeat_nonneg heps0 _) (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (by simpa using hKshift)
      (by simpa using hBk.norm)
    have hKint : (∫ xi, K (eta - xi) ^ (2 : ℝ)) = ∫ z, K z ^ (2 : ℝ) :=
      integral_sub_left_eq_self (fun z => K z ^ (2 : ℝ)) volume eta
    have hBbound := fiber_L2_le B hBL2 k
    simp only [mixedCoeffSquareIntegrand] at hBbound
    have hBeLp : (eLpNorm (B k) 2 volume).toReal ≤ mixedL2Norm B := by
      have heq : (eLpNorm (B k) 2 volume).toReal =
          Real.sqrt ((∫⁻ xi, enorm (B k xi) ^ 2 ∂volume).toReal) := by
        rw [eLpNorm_fiber_eq B k hBk.aestronglyMeasurable, ← ENNReal.toReal_rpow]
        exact (Real.sqrt_eq_rpow _).symm
      rw [heq]
      exact hBbound
    have hmain : gevWeight lam s k eta * ‖heatConvolution eps (b k) eta‖ ≤ C := by
      have hconv : heatConvolution eps (b k) eta =
          ∫ xi, (thetaepsHeat eps (eta - xi) : ℂ) * b k xi := by
        simpa [heatConvolution] using (integral_sub_left_eq_self
          (fun xi => (thetaepsHeat eps xi : ℂ) * b k (eta - xi)) volume eta).symm
      calc
        _ ≤ ∫ xi, gevWeight lam s k eta *
            (thetaepsHeat eps (eta - xi) * ‖b k xi‖) := by
          rw [hconv]
          refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (gevWeight_pos _ _ _ _).le).trans_eq ?_
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with xi
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (thetaepsHeat_nonneg heps0 (eta - xi))]
        _ ≤ ∫ xi, K (eta - xi) * ‖B k xi‖ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun xi => mul_nonneg
            (gevWeight_pos _ _ _ _).le (mul_nonneg (thetaepsHeat_nonneg heps0 _)
            (norm_nonneg _)))
          (by simpa [mul_comm] using
            (memLp_one_iff_integrable.mp (MemLp.mul' hBk.norm hKshift)))
          (Filter.Eventually.of_forall fun xi => by
            simpa [mul_assoc] using htransport xi)
        _ ≤ (∫ xi, K (eta - xi) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∫ xi, ‖B k xi‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hcs
        _ ≤ Real.sqrt (∫ z, ‖K z‖ ^ 2) * mixedL2Norm B := by
          rw [hKint, ← Real.sqrt_eq_rpow]
          have hBsqrt : (∫ xi, ‖B k xi‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
              (eLpNorm (B k) 2 volume).toReal := by
            simp only [Real.rpow_two]
            simpa only [Real.sqrt_eq_rpow] using
              (eLpNorm_two_toReal_eq_sqrt hBk).symm
          rw [hBsqrt]
          have hKeq : (∫ z, K z ^ (2 : ℝ)) = ∫ z, ‖K z‖ ^ 2 := by
            apply integral_congr_ae
            filter_upwards with z
            rw [Real.rpow_two,
              Real.norm_of_nonneg (by
                dsimp [K, heatPointwiseKernel]
                exact mul_nonneg (thetaepsHeat_nonneg heps0 z) (Real.exp_pos _).le)]
          rw [hKeq]
          exact mul_le_mul_of_nonneg_left hBeLp (Real.sqrt_nonneg _)
        _ = C := rfl
    rw [gevWeight] at hmain
    have hwpos := Real.exp_pos (lam * bracket k eta ^ s)
    calc
      ‖heatConvolution eps (b k) eta‖ =
          (Real.exp (lam * bracket k eta ^ s) * ‖heatConvolution eps (b k) eta‖) /
            Real.exp (lam * bracket k eta ^ s) := by field_simp
      _ ≤ C / Real.exp (lam * bracket k eta ^ s) :=
        div_le_div_of_nonneg_right hmain hwpos.le
      _ = C * Real.exp (-(lam * bracket k eta ^ s)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
      _ = C * Real.exp (-(lam * mixedBracket k eta ^ s)) := by
        congr 3
        simp only [bracket, mixedBracket, freqSq, latticeNorm_sq]

end

end LandauDamping.IndepMV
