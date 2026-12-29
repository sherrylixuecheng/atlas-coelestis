import Coelestis.QuantumFieldTheory.EuclideanBubbleInvariantContinuation
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Separate vertical boundary values of the Euclidean Pauli–Villars bubble (QF-32)

For positive internal masses and fixed real invariant s, the real log
modulus of the Feynman denominator is integrable on the parameter interval,
including at simple and double roots. Above the real invariant axis the
regularized denominator has modulus at least the modulus of the real
denominator. This gives a common integrable bound for its log modulus under
small vertical shifts. Conjugacy below the axis and the previously verified
jump then identify each edge as the real log-modulus integral plus or minus
half the jump. This includes the physical and regulator thresholds.
Only vertical limits at fixed s are considered. A Lorentzian contour
rotation, removing the regulator and more general cuts are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace Coelestis.QuantumFieldTheory

/-- The real logarithmic boundary term for one pair of internal masses. -/
noncomputable def bubbleInvariantBoundaryReal (a b s : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, Real.log |unequalBubbleDenominator a b s x|

private theorem bubble_edge_denominator_eq (a b s ε x : ℝ) :
    bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x =
      (unequalBubbleDenominator a b s x : ℂ) - ((ε * (x * (1 - x)) : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp [bubbleInvariantDenominator, unequalBubbleDenominator, Complex.mul_re]
    ring
  · simp [bubbleInvariantDenominator, Complex.mul_im]

private theorem bubble_edge_denominator_slit (a b s ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hε : ε ≠ 0) {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) :
    bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x ∈ Complex.slitPlane := by
  rw [bubble_edge_denominator_eq, Complex.mem_slitPlane_iff]
  by_cases hx₀ : x = 0
  · left
    simpa [hx₀, unequalBubbleDenominator, Complex.mul_re, ← Complex.ofReal_pow] using sq_pos_of_pos hb
  by_cases hx₁ : x = 1
  · left
    simpa [hx₁, unequalBubbleDenominator, Complex.mul_re, ← Complex.ofReal_pow] using sq_pos_of_pos ha
  · right
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_sub, neg_ne_zero]
    exact mul_ne_zero hε (mul_ne_zero hx₀ (sub_ne_zero.mpr (Ne.symm hx₁)))

private theorem bubble_edge_log_integrable (a b s ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hε : ε ≠ 0) :
    IntegrableOn (fun x ↦ Complex.log (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x))
      (Icc (0 : ℝ) 1) := by
  have hDen : Continuous (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ)) := by
    unfold bubbleInvariantDenominator unequalBubbleDenominator
    fun_prop
  exact (hDen.continuousOn.clog
    (fun _ hx ↦ bubble_edge_denominator_slit a b s ε ha hb hε hx)).integrableOn_Icc

private theorem bubble_edge_real_log_integrable (a b s : ℝ) :
    IntegrableOn (fun x ↦ Real.log |unequalBubbleDenominator a b s x|) (Icc (0 : ℝ) 1) := by
  have hx : AnalyticOnNhd ℝ (fun x : ℝ ↦ x) (uIcc (0 : ℝ) 1) := analyticOnNhd_id
  have hOne := (analyticOnNhd_const (v := (1 : ℝ))).sub hx
  have hDen : AnalyticOnNhd ℝ (unequalBubbleDenominator a b s) (uIcc (0 : ℝ) 1) := by
    unfold unequalBubbleDenominator
    exact ((hx.mul analyticOnNhd_const).add (hOne.mul analyticOnNhd_const)).sub
      ((hx.mul hOne).mul analyticOnNhd_const)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (by simpa [Real.log_abs, Function.comp_def] using hDen.meromorphicOn.intervalIntegrable_log)

private theorem bubble_edge_denominator_ae_nonzero (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), unequalBubbleDenominator a b s x ≠ 0 := by
  have hAvoid (e : ℝ) : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ≠ e :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  by_cases hs : (a + b) ^ 2 < s
  · filter_upwards [hAvoid (unequalBubbleRootLow a b s), hAvoid (unequalBubbleRootHigh a b s)]
      with x hx₁ hx₂
    rw [unequal_bubble_denominator_factor a b s ha hb hs]
    exact mul_ne_zero ((sq_nonneg _).trans_lt hs).ne'
      (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1)),
      hAvoid (b / (a + b))] with x hx hx₀
    exact (unequal_bubble_denominator_pos_below a b s ha hb (le_of_not_gt hs) x hx hx₀).ne'

/-- The integrable real log modulus gives the limit of the real part of
the one-pair bubble along the upper vertical edge. -/
theorem bubble_invariant_log_real_upper_limit (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x ↦ Real.log |unequalBubbleDenominator a b s x|) (Icc (0 : ℝ) 1) ∧
    Tendsto (fun ε : ℝ ↦ (bubbleInvariantLog a b (⟨s, ε⟩ : ℂ)).re)
      (𝓝[>] 0) (𝓝 (bubbleInvariantBoundaryReal a b s)) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc 0 1
  let y := unequalBubbleDenominator a b s
  let q (x : ℝ) := x * (1 - x)
  let F (ε x : ℝ) := Real.log ‖bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x‖
  have hInt := bubble_edge_real_log_integrable a b s
  refine ⟨hInt, ?_⟩
  have hInside : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hy := bubble_edge_denominator_ae_nonzero a b s ha hb
  have hSize : Continuous (fun x ↦ |y x| + |q x|) := by
    unfold y q unequalBubbleDenominator
    fun_prop
  obtain ⟨xm, _, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hSize.continuousOn
  let B := 1 + (|y xm| + |q xm|)
  have hB : 1 ≤ B := le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hLimit : Tendsto (fun ε : ℝ ↦ ∫ x, F ε x ∂μ) (𝓝[>] 0)
      (𝓝 (bubbleInvariantBoundaryReal a b s)) := by
    unfold bubbleInvariantBoundaryReal
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖Real.log |y x|‖ + Real.log B)
    · exact Eventually.of_forall fun ε ↦ by
        have hC : Continuous (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ)) := by
          unfold bubbleInvariantDenominator unequalBubbleDenominator
          fun_prop
        exact (Real.measurable_log.comp hC.norm.measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε hε₁
      filter_upwards [hInside, hy] with x hx hyx
      have hεpos : 0 < ε := hε
      have hεlt : ε < 1 := hε₁
      have hLower : |y x| ≤ ‖bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x‖ := by
        simpa [bubble_edge_denominator_eq, y, Complex.mul_re] using
          Complex.abs_re_le_norm (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x)
      have hUpper : ‖bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x‖ ≤ B := by
        rw [bubble_edge_denominator_eq]
        change ‖(y x : ℂ) - ((ε * q x : ℝ) : ℂ) * I‖ ≤ B
        refine (norm_sub_le _ _).trans ?_
        simp only [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hεpos]
        have hMul := mul_le_mul_of_nonneg_right hεlt.le (abs_nonneg (q x))
        have hMaxBound := hMax hx
        change |y x| + |q x| ≤ |y xm| + |q xm| at hMaxBound
        dsimp [B]
        linarith only [hMul, hMaxBound]
      have hLogLower := Real.log_le_log (abs_pos.mpr hyx) hLower
      have hLogUpper := Real.log_le_log ((abs_pos.mpr hyx).trans_le hLower) hUpper
      change |Real.log ‖bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x‖| ≤
        abs (Real.log (abs (y x))) + Real.log B
      rw [abs_le]
      constructor
      · linarith only [hLogLower, neg_abs_le (Real.log |y x|), Real.log_nonneg hB]
      · linarith only [hLogUpper, abs_nonneg (Real.log |y x|)]
    · exact hInt.norm.add (integrable_const _)
    · filter_upwards [hy] with x hyx
      have hC : Continuous (fun ε : ℝ ↦ bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x) := by
        simp_rw [bubble_edge_denominator_eq]
        fun_prop
      have hNonzero : ‖bubbleInvariantDenominator a b (⟨s, 0⟩ : ℂ) x‖ ≠ 0 := by
        simp [bubble_edge_denominator_eq, hyx]
      have hPt := (hC.norm.continuousAt.log hNonzero).tendsto
        |>.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa [F, bubble_edge_denominator_eq, Complex.norm_real, Real.norm_eq_abs] using hPt
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  unfold bubbleInvariantLog
  let f (x : ℝ) := Complex.log (bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x)
  have hRe : (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
    (integral_re (bubble_edge_log_integrable a b s ε ha hb (mem_Ioi.mp hε).ne')).symm
  rw [hRe]
  simp only [f, Complex.log_re, F]

private theorem bubble_edge_log_conj (a b s ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    bubbleInvariantLog a b (⟨s, -ε⟩ : ℂ) = conj (bubbleInvariantLog a b (⟨s, ε⟩ : ℂ)) := by
  unfold bubbleInvariantLog
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
    with x hx
  have hArg := (Complex.mem_slitPlane_iff_arg.mp
    (bubble_edge_denominator_slit a b s ε ha hb hε.ne' hx)).1
  rw [← Complex.log_conj _ hArg]
  congr 1
  simp [bubble_edge_denominator_eq]

private theorem bubble_pv_edge_conj (a b M s ε : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hM : 0 < M) (hε : 0 < ε) :
    euclideanBubblePVAnalytic a b M (⟨s, -ε⟩ : ℂ) =
      conj (euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)) := by
  unfold euclideanBubblePVAnalytic
  rw [bubble_edge_log_conj M M s ε hM hM hε, bubble_edge_log_conj a b s ε ha hb hε]
  simp [← Complex.ofReal_pow]

/-- Each vertical edge exists separately and equals the real logarithmic
term plus or minus half the invariant jump. -/
theorem euclidean_bubble_pv_invariant_edges (a b M s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    let R := (Real.pi ^ 2 * (bubbleInvariantBoundaryReal M M s - bubbleInvariantBoundaryReal a b s) : ℝ)
    let J := (Real.pi : ℂ) ^ 2 * (unequalBubbleDiscLimit M M s - unequalBubbleDiscLimit a b s)
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((R : ℂ) + J / 2)) ∧
    Tendsto (fun ε : ℝ ↦ euclideanBubblePVAnalytic a b M (⟨s, -ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((R : ℂ) - J / 2)) := by
  dsimp only
  have hReal :
      Tendsto (fun ε : ℝ ↦ (euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)).re)
        (𝓝[>] 0) (𝓝 (Real.pi ^ 2 *
          (bubbleInvariantBoundaryReal M M s - bubbleInvariantBoundaryReal a b s))) := by
    have h := ((bubble_invariant_log_real_upper_limit M M s hM hM).2.sub
      (bubble_invariant_log_real_upper_limit a b s ha hb).2).const_mul (Real.pi ^ 2)
    simpa only [euclideanBubblePVAnalytic, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  have hRealC := (Complex.continuous_ofReal.continuousAt.tendsto).comp hReal
  have hHalfJump := (euclidean_bubble_pv_invariant_jump a b M s ha hb hM).div_const (2 : ℂ)
  constructor
  · refine (hRealC.add hHalfJump).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [bubble_pv_edge_conj a b M s ε ha hb hM (mem_Ioi.mp hε)]
    change ((euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)).re : ℂ) + _ = _
    rw [Complex.re_eq_add_conj]
    ring
  · refine (hRealC.sub hHalfJump).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [bubble_pv_edge_conj a b M s ε ha hb hM (mem_Ioi.mp hε)]
    change ((euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ)).re : ℂ) - _ = _
    rw [Complex.re_eq_add_conj]
    ring

end Coelestis.QuantumFieldTheory
