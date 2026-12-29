import Coelestis.QuantumFieldTheory.EuclideanBubbleDispersion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# QF-231 · The once-subtracted bubble dispersion integral on the cut plane

For positive internal masses, the normal threshold is `k = (a+b)^2`.
The cut weight from the real two-particle jump defines a once-subtracted
complex dispersion kernel. Every off-cut point has a neighborhood on
which that kernel and its complex derivative have an integrable
inverse-square spectral bound. The dispersion integral is holomorphic
there and equals the zero-subtracted invariant bubble. The equality uses
the known spacelike formula and analytic uniqueness for the connected
cut plane. Boundary values on the cut and other diagrams are separate.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Invariant plane with the closed normal-threshold ray removed. -/
def unequalBubbleDispersionDomain (a b : ℝ) : Set ℂ :=
  {z | z.re < (a + b) ^ 2 ∨ z.im ≠ 0}

/-- Once-subtracted spectral kernel with the physical unequal-mass cut weight. -/
noncomputable def unequalBubbleComplexDispersionKernel (a b : ℝ) (z : ℂ) (w : ℝ) : ℂ :=
  (unequalBubbleCutWeight a b w : ℂ) * (z / ((w : ℂ) * ((w : ℂ) - z)))

/-- Complex dispersion integral in the four-dimensional Euclidean normalization. -/
noncomputable def unequalBubbleComplexDispersion (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * ∫ w in Ioi ((a + b) ^ 2), unequalBubbleComplexDispersionKernel a b z w

private theorem unequalBubbleDispersionDomain_open (a b : ℝ) :
    IsOpen (unequalBubbleDispersionDomain a b) := by
  change IsOpen ({z : ℂ | z.re < (a + b) ^ 2} ∪ {z : ℂ | z.im ≠ 0})
  exact (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

private theorem unequalBubbleCutWeight_bounds (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ unequalBubbleCutWeight a b w ∧ unequalBubbleCutWeight a b w ≤ 1 := by
  rw [← (unequal_bubble_cut_weight_measure a b w ha hb).1]
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have hMass : μ.real univ = 1 := by
    simp [μ, measureReal_restrict_apply]
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  exact (measureReal_mono (μ := μ) (subset_univ _)).trans (le_of_eq hMass)

/-- A common inverse-square majorant controls the dispersion kernel and its invariant
derivative on a closed neighborhood of any off-cut point. -/
theorem unequal_bubble_dispersion_local_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ unequalBubbleDispersionDomain a b) :
    ∃ r > 0, ∃ C > 0, Metric.closedBall z r ⊆ unequalBubbleDispersionDomain a b ∧
      ∀ u ∈ Metric.closedBall z r, ∀ w ∈ Ioi ((a + b) ^ 2),
        ‖unequalBubbleComplexDispersionKernel a b u w‖ ≤ C / w ^ 2 ∧
        ‖(unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - u) ^ 2‖ ≤ C / w ^ 2 := by
  let k := (a + b) ^ 2
  have hk : 0 < k := sq_pos_of_pos (add_pos ha hb)
  obtain ⟨R, hR, hRO⟩ := Metric.mem_nhds_iff.mp
    ((unequalBubbleDispersionDomain_open a b).mem_nhds hz)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let B := Metric.closedBall z r
  have hB : B ⊆ unequalBubbleDispersionDomain a b := fun u hu =>
    hRO (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (by dsimp [r]; linarith)))
  have hzB : z ∈ B := Metric.mem_closedBall_self hr.le
  let P := B ×ˢ Icc (0 : ℝ) k⁻¹
  let f (p : ℂ × ℝ) := ‖1 - (p.2 : ℂ) * p.1‖
  have hCompact : IsCompact P := (isCompact_closedBall z r).prod isCompact_Icc
  have hCont : Continuous f := by unfold f; fun_prop
  obtain ⟨p, hp, hMin⟩ := hCompact.exists_isMinOn
    ⟨(z, 0), hzB, ⟨le_refl _, inv_nonneg.mpr hk.le⟩⟩ hCont.continuousOn
  let d := f p
  have hd : 0 < d := by
    change 0 < ‖1 - (p.2 : ℂ) * p.1‖
    rw [norm_pos_iff, sub_ne_zero]
    intro hEq
    have hRe : 1 = p.2 * p.1.re := by
      simpa [Complex.mul_re] using congrArg Complex.re hEq
    have hIm : 0 = p.2 * p.1.im := by
      simpa [Complex.mul_im] using congrArg Complex.im hEq
    have hu : 0 < p.2 := hp.2.1.lt_of_ne (by intro h; simp [← h] at hRe)
    have hk₁ := mul_le_mul_of_nonneg_right hp.2.2 hk.le
    rw [inv_mul_cancel₀ hk.ne', hRe] at hk₁
    have hkRe : k ≤ p.1.re := le_of_not_gt fun hlt =>
      (mul_lt_mul_of_pos_left hlt hu).not_ge hk₁
    have hzIm : p.1.im = 0 := (mul_eq_zero.mp hIm.symm).resolve_left hu.ne'
    rcases hB hp.1 with hpRe | hpIm
    · exact hpRe.not_ge hkRe
    · exact hpIm hzIm
  let C := max ((‖z‖ + r) / d) (d ^ 2)⁻¹
  have hC : 0 < C := (show 0 < (d ^ 2)⁻¹ by positivity).trans_le (le_max_right _ _)
  refine ⟨r, hr, C, hC, hB, ?_⟩
  intro u hu w hw
  have hwPos : 0 < w := hk.trans hw
  have hInv : w⁻¹ ∈ Icc (0 : ℝ) k⁻¹ :=
    ⟨inv_nonneg.mpr hwPos.le, inv_anti₀ hk hw.le⟩
  have hLocal : d ≤ ‖1 - ((w⁻¹ : ℝ) : ℂ) * u‖ :=
    Filter.eventually_principal.mp hMin (u, w⁻¹) ⟨hu, hInv⟩
  have hFactor : (w : ℂ) * (1 - ((w⁻¹ : ℝ) : ℂ) * u) = (w : ℂ) - u := by
    rw [mul_sub, mul_one, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hwPos.ne',
      Complex.ofReal_one, one_mul]
  have hGap : d * w ≤ ‖(w : ℂ) - u‖ := by
    rw [← hFactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwPos, mul_comm w]
    exact mul_le_mul_of_nonneg_right hLocal hwPos.le
  have hNorm : ‖u‖ ≤ ‖z‖ + r := by
    have hDist : ‖u - z‖ ≤ r := by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hu
    calc
      ‖u‖ = ‖u - z + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + r := by linarith
  obtain ⟨hW0, hW1⟩ := unequalBubbleCutWeight_bounds a b w ha hb
  have hDen : d * w ^ 2 ≤ w * ‖(w : ℂ) - u‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hGap hwPos.le]
  constructor
  · simp only [unequalBubbleComplexDispersionKernel, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hW0, abs_of_pos hwPos]
    calc
      _ ≤ 1 * (‖u‖ / (w * ‖(w : ℂ) - u‖)) :=
        mul_le_mul_of_nonneg_right hW1 (by positivity)
      _ ≤ (‖z‖ + r) / (d * w ^ 2) := by
        rw [one_mul]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hDen).trans
          (div_le_div_of_nonneg_right hNorm (by positivity))
      _ = ((‖z‖ + r) / d) / w ^ 2 := (div_div _ _ _).symm
      _ ≤ C / w ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
    have hGapSq : (d * w) ^ 2 ≤ ‖(w : ℂ) - u‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hGap 2
    calc
      _ ≤ 1 / ‖(w : ℂ) - u‖ ^ 2 := div_le_div_of_nonneg_right hW1 (sq_nonneg _)
      _ ≤ 1 / (d * w) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hGapSq
      _ = (d ^ 2)⁻¹ / w ^ 2 := by rw [mul_pow, ← div_div, one_div]
      _ ≤ C / w ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

private theorem unequalBubbleCutWeight_measurable (a b : ℝ) :
    Measurable (unequalBubbleCutWeight a b) := by
  have hPoly : Continuous (fun w => unequalBubbleKallen w (a ^ 2) (b ^ 2)) := by
    unfold unequalBubbleKallen
    fun_prop
  unfold unequalBubbleCutWeight
  exact Measurable.ite measurableSet_Ioi (hPoly.sqrt.measurable.div measurable_id) measurable_const

private theorem unequalBubbleDispersionKernel_deriv (a b : ℝ) {u : ℂ}
    (hu : u ∈ unequalBubbleDispersionDomain a b) {w : ℝ} (hw : 0 < w)
    (hwCut : (a + b) ^ 2 < w) :
    HasDerivAt (fun v => unequalBubbleComplexDispersionKernel a b v w)
      ((unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - u) ^ 2) u := by
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hPole : (w : ℂ) - u ≠ 0 := by
    intro h
    have hEq := sub_eq_zero.mp h
    have hRe : w = u.re := by simpa using congrArg Complex.re hEq
    have hIm : 0 = u.im := by simpa using congrArg Complex.im hEq
    rcases hu with huRe | huIm
    · exact (huRe.trans hwCut).ne hRe.symm
    · exact huIm hIm.symm
  have hDen := ((hasDerivAt_const u (w : ℂ)).fun_sub (hasDerivAt_id' u)).const_mul (w : ℂ)
  have hQuot := (hasDerivAt_id' u).fun_div hDen (mul_ne_zero hwC hPole)
  refine (hQuot.const_mul (unequalBubbleCutWeight a b w : ℂ)).congr_deriv ?_
  simp only [zero_sub, one_mul]
  field_simp
  ring

set_option maxHeartbeats 500000 in
/-- The spectral integral converges absolutely off the cut and can be differentiated there. -/
theorem unequal_bubble_complex_dispersion_hasDerivAt (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ unequalBubbleDispersionDomain a b) :
    IntegrableOn (unequalBubbleComplexDispersionKernel a b z) (Ioi ((a + b) ^ 2)) ∧
      HasDerivAt (unequalBubbleComplexDispersion a b)
        ((Real.pi : ℂ) ^ 2 * ∫ w in Ioi ((a + b) ^ 2),
          (unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - z) ^ 2) z := by
  let k := (a + b) ^ 2
  have hk : 0 < k := sq_pos_of_pos (add_pos ha hb)
  let μ : Measure ℝ := volume.restrict (Ioi k)
  let F := unequalBubbleComplexDispersionKernel a b
  let G (u : ℂ) (w : ℝ) := (unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - u) ^ 2
  obtain ⟨r, hr, C, _, hSlit, hBounds⟩ := unequal_bubble_dispersion_local_bound a b ha hb hz
  let B := Metric.closedBall z r
  have hB : B ∈ 𝓝 z := Metric.closedBall_mem_nhds z hr
  have hzB : z ∈ B := Metric.mem_closedBall_self hr.le
  have hAe : ∀ᵐ w ∂μ, w ∈ Ioi k := ae_restrict_mem measurableSet_Ioi
  have hW : Measurable (fun w => (unequalBubbleCutWeight a b w : ℂ)) :=
    (unequalBubbleCutWeight_measurable a b).complex_ofReal
  have hDiff (u : ℂ) : Measurable (fun w : ℝ => (w : ℂ) - u) :=
    Complex.measurable_ofReal.sub measurable_const
  have hF (u : ℂ) : Measurable (F u) := by
    have hConst : Measurable (fun _ : ℝ => u) := measurable_const
    have hProd : Measurable (fun w : ℝ => (w : ℂ) * ((w : ℂ) - u)) :=
      Complex.measurable_ofReal.mul (hDiff u)
    unfold F unequalBubbleComplexDispersionKernel
    exact hW.mul (hConst.div hProd)
  have hG (u : ℂ) : Measurable (G u) := by
    unfold G
    exact hW.div ((hDiff u).pow_const 2)
  have hBound : Integrable (fun w : ℝ => C / w ^ 2) μ := by
    refine ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hk).const_mul C).congr ?_
    filter_upwards [hAe] with w hw
    have hwPos : 0 < w := hk.trans hw
    rw [Real.rpow_neg hwPos.le, Real.rpow_two, div_eq_mul_inv]
  have hInt : Integrable (F z) μ := hBound.mono' (hF z).aestronglyMeasurable
    (hAe.mono fun w hw => (hBounds z hzB w hw).1)
  have hDom : ∀ᵐ w ∂μ, ∀ u ∈ B, ‖G u w‖ ≤ C / w ^ 2 :=
    hAe.mono fun w hw u hu => (hBounds u hu w hw).2
  have hDeriv : ∀ᵐ w ∂μ, ∀ u ∈ B, HasDerivAt (fun v => F v w) (G u w) u :=
    hAe.mono fun w hw u hu => unequalBubbleDispersionKernel_deriv a b (hSlit hu) (hk.trans hw) hw
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hB
    (Eventually.of_forall fun u => (hF u).aestronglyMeasurable) hInt
    (hG z).aestronglyMeasurable hDom hBound hDeriv).2
  exact ⟨hInt, hD.const_mul _⟩

private theorem unequalBubbleDispersionDomain_preconnected (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) : IsPreconnected (unequalBubbleDispersionDomain a b) := by
  have hk : 0 < (a + b) ^ 2 := sq_pos_of_pos (add_pos ha hb)
  have hZero : (0 : ℂ) ∈ unequalBubbleDispersionDomain a b := Or.inl (by simpa using hk)
  have hStar : StarConvex ℝ (0 : ℂ) (unequalBubbleDispersionDomain a b) := by
    intro z hz α β hα hβ hSum
    rw [smul_zero, zero_add]
    rcases eq_or_lt_of_le hβ with hZeroβ | hPosβ
    · rw [← hZeroβ, zero_smul]
      exact hZero
    · rcases hz with hzRe | hzIm
      · left
        rw [Complex.smul_re]
        have hβle : β ≤ 1 := by linarith
        exact (mul_lt_mul_of_pos_left hzRe hPosβ).trans_le
          (by nlinarith [mul_nonneg (sub_nonneg.mpr hβle) hk.le])
      · exact Or.inr (by rw [Complex.smul_im]; exact mul_ne_zero hPosβ.ne' hzIm)
  exact (hStar.isPathConnected hZero).isConnected.isPreconnected

private theorem unequalBubblePhysical_holomorphic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (euclideanBubbleZeroSubtracted a b) (unequalBubbleDispersionDomain a b) := by
  let U := unequalBubbleDispersionDomain a b
  let F (M : ℝ) (z : ℂ) :=
    euclideanBubblePVAnalytic a b M z - euclideanBubblePVAnalytic a b M 0
  have hOpen : IsOpen U := unequalBubbleDispersionDomain_open a b
  have hAnalytic : ∀ᶠ M in atTop, DifferentiableOn ℂ (F M) U := by
    filter_upwards [eventually_gt_atTop (a + b)] with M hM
    have hMPos := (add_pos ha hb).trans hM
    have hMass : (a + b) ^ 2 ≤ (M + M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hD := euclidean_bubble_pv_analytic_holomorphic a b M ha hb hMPos
    rw [min_eq_left hMass] at hD
    exact hD.sub_const _
  have hUniform : TendstoLocallyUniformlyOn F (euclideanBubbleZeroSubtracted a b) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen]
    intro K _ hK
    obtain ⟨R, hR⟩ := hK.bddAbove_image (f := fun z : ℂ => ‖z‖) continuous_norm.continuousOn
    have hPow : Tendsto (fun M : ℝ => M ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    have hInv : Tendsto (fun M : ℝ => (M ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hPow
    have hBound := hInv.const_mul (Real.pi ^ 2 * (3 / 8) * R)
    rw [mul_zero] at hBound
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hPow.eventually_ge_atTop (R / 2),
      (tendsto_order.1 hBound).2 ε hε] with M hM hMR hεM
    intro z hz
    have hzR : ‖z‖ ≤ R := hR ⟨z, hz, rfl⟩
    rw [dist_comm, dist_eq_norm]
    exact ((euclidean_bubble_pv_zero_subtracted_error a b M z hM (by linarith)).trans
      (by gcongr)).trans_lt hεM
  exact hUniform.differentiableOn hAnalytic hOpen

private theorem unequalBubbleComplexDispersion_spacelike (a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    euclideanBubbleZeroSubtracted a b ((-t : ℝ) : ℂ) =
      unequalBubbleComplexDispersion a b ((-t : ℝ) : ℂ) := by
  let F (w : ℝ) := unequalBubbleCutWeight a b w * (t / (w * (w + t)))
  have h := (euclidean_bubble_spacelike_once_subtracted_dispersion a b t ha hb ht).2
  change euclideanBubbleZeroSubtracted a b ((-t : ℝ) : ℂ) =
    -((Real.pi : ℂ) ^ 2 * ((∫ w in Ioi ((a + b) ^ 2), F w : ℝ) : ℂ)) at h
  have hIntegral : (∫ w in Ioi ((a + b) ^ 2), unequalBubbleComplexDispersionKernel a b (-t : ℝ) w)
      = -((∫ w in Ioi ((a + b) ^ 2), F w : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro w _
    simp [unequalBubbleComplexDispersionKernel, F, Complex.ofReal_div, Complex.ofReal_mul,
      sub_neg_eq_add, neg_div, mul_neg]
  rw [h, unequalBubbleComplexDispersion, hIntegral]
  ring

/-- The actual complex dispersion integral equals the zero-subtracted bubble
throughout the invariant cut plane. -/
theorem euclidean_bubble_once_subtracted_dispersion_cutPlane (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    EqOn (euclideanBubbleZeroSubtracted a b) (unequalBubbleComplexDispersion a b)
      (unequalBubbleDispersionDomain a b) := by
  have hOpen := unequalBubbleDispersionDomain_open a b
  have hLog := (unequalBubblePhysical_holomorphic a b ha hb).analyticOnNhd hOpen
  have hD : DifferentiableOn ℂ (unequalBubbleComplexDispersion a b)
      (unequalBubbleDispersionDomain a b) := fun _ hz =>
    (unequal_bubble_complex_dispersion_hasDerivAt a b ha hb hz).2.differentiableAt.differentiableWithinAt
  have hDisp := hD.analyticOnNhd hOpen
  have hZero : (0 : ℂ) ∈ unequalBubbleDispersionDomain a b :=
    Or.inl (by simpa using sq_pos_of_pos (add_pos ha hb))
  refine hLog.eqOn_of_preconnected_of_mem_closure hDisp
    (unequalBubbleDispersionDomain_preconnected a b ha hb) hZero ?_
  have hReal : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by simp
  have hOfReal : ContinuousAt Complex.ofReal (0 : ℝ) := Complex.continuous_ofReal.continuousAt
  have hImage : (0 : ℂ) ∈ closure (((↑) : ℝ → ℂ) '' Iio (0 : ℝ)) := by
    simpa using mem_closure_image hOfReal hReal
  apply closure_mono ?_ hImage
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s < 0 := hs
  refine ⟨?_, ?_⟩
  · simpa using unequalBubbleComplexDispersion_spacelike a b (-s) ha hb (neg_nonneg.mpr hs'.le)
  · simpa using hs'.ne

end Coelestis.QuantumFieldTheory
