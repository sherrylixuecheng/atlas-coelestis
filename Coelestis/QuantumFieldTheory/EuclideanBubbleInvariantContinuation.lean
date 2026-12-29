import Coelestis.QuantumFieldTheory.EuclideanBubbleFourDimensional

/-!
# QF-32 · Invariant continuation of the four-dimensional Euclidean scalar bubble

Take two positive internal masses and one positive Pauli–Villars mass. The
Euclidean bubble extends holomorphically to the invariant plane slit from
the first of the physical and regulator thresholds. The upper-minus-lower
jump is the difference of the corresponding unequal-mass cut coefficients.

For holomorphy, the logarithm arguments stay off its cut and a compact
Feynman-parameter interval bounds the complex derivative locally. Near
the real cut, the external invariant induces the width `ε x (1 - x)`.
The log jump is bounded by `2π` and agrees in the limit with the
constant-width jump away from the at most two denominator roots.

This starts from the four-dimensional Euclidean integral. The Lorentzian
contour rotation and general one-loop graphs remain separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Feynman denominator at a complex external invariant. -/
def bubbleInvariantDenominator (a b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((unequalBubbleDenominator a b 0 x : ℝ) : ℂ) - z * ((x * (1 - x) : ℝ) : ℂ)

/-- Principal-branch log integral for one pair of internal masses. -/
noncomputable def bubbleInvariantLog (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1, Complex.log (bubbleInvariantDenominator a b z x)

/-- Pauli–Villars difference with the four-dimensional Euclidean normalization. -/
noncomputable def euclideanBubblePVAnalytic (a b M : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * (bubbleInvariantLog M M z - bubbleInvariantLog a b z)

private theorem bubble_invariant_denominator_edge (a b s ε x : ℝ) :
    bubbleInvariantDenominator a b (⟨s, ε⟩ : ℂ) x =
      (unequalBubbleDenominator a b s x : ℂ) - ((ε * (x * (1 - x)) : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp [bubbleInvariantDenominator, unequalBubbleDenominator, Complex.mul_re]
    ring
  · simp [bubbleInvariantDenominator, Complex.mul_im]

private theorem bubble_invariant_denominator_slit {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z.re < (a + b) ^ 2 ∨ z.im ≠ 0) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    bubbleInvariantDenominator a b z x ∈ Complex.slitPlane := by
  have hRe : (bubbleInvariantDenominator a b z x).re = unequalBubbleDenominator a b z.re x := by
    simp only [bubbleInvariantDenominator, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    unfold unequalBubbleDenominator
    ring
  have hIm : (bubbleInvariantDenominator a b z x).im = -(z.im * (x * (1 - x))) := by
    simp [bubbleInvariantDenominator, Complex.mul_im]
  rw [Complex.mem_slitPlane_iff, hRe, hIm]
  rcases eq_or_lt_of_le (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) with hq | hq
  · left
    have hx01 : x = 0 ∨ x = 1 := (mul_eq_zero.mp hq.symm).imp id
      (fun h => (sub_eq_zero.mp h).symm)
    rcases hx01 with rfl | rfl
    · simpa [unequalBubbleDenominator] using sq_pos_of_pos hb
    · simpa [unequalBubbleDenominator] using sq_pos_of_pos ha
  · rcases hz with hs | hs
    · left
      have hf : unequalBubbleDenominator a b z.re x =
          (x * a - (1 - x) * b) ^ 2 + (x * (1 - x)) * ((a + b) ^ 2 - z.re) := by
        unfold unequalBubbleDenominator
        ring
      rw [hf]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hq (sub_pos.mpr hs))
    · exact Or.inr (neg_ne_zero.mpr (mul_ne_zero hs hq.ne'))

private theorem bubble_invariant_continuousOn_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z.re < (a + b) ^ 2 ∨ z.im ≠ 0) :
    ContinuousOn (fun x => Complex.log (bubbleInvariantDenominator a b z x))
      (Icc (0 : ℝ) 1) := by
  have hD : Continuous (bubbleInvariantDenominator a b z) := by
    unfold bubbleInvariantDenominator unequalBubbleDenominator
    fun_prop
  exact hD.continuousOn.clog (fun _ hx => bubble_invariant_denominator_slit ha hb hz hx)

set_option maxHeartbeats 600000 in
private theorem bubble_invariant_log_holomorphic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (bubbleInvariantLog a b) {z | z.re < (a + b) ^ 2 ∨ z.im ≠ 0} := by
  intro z hz
  let F (w : ℂ) (x : ℝ) := Complex.log (bubbleInvariantDenominator a b w x)
  let G (w : ℂ) (x : ℝ) := -((x * (1 - x) : ℝ) : ℂ) / bubbleInvariantDenominator a b w x
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let U : Set ℂ := {w | w.re < (a + b) ^ 2 ∨ w.im ≠ 0}
  have hOpen : IsOpen U := by
    change IsOpen ({w : ℂ | w.re < (a + b) ^ 2} ∪ {w : ℂ | w.im ≠ 0})
    exact (isOpen_lt Complex.continuous_re continuous_const).union
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds (show z ∈ U from hz))
  let B := Metric.closedBall z (r / 2)
  have hB : B ⊆ U := fun w hw => hball (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hw).trans_lt (by linarith)))
  have hzB : z ∈ B := Metric.mem_closedBall_self (by positivity)
  have hBN : B ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by positivity)
  have hC (w : ℂ) (hw : w ∈ B) : ContinuousOn (F w) (Icc 0 1) :=
    bubble_invariant_continuousOn_log ha hb (hB hw)
  have hNum : Continuous (fun p : ℂ × ℝ => -((p.2 * (1 - p.2) : ℝ) : ℂ)) := by
    fun_prop
  have hDen : Continuous (fun p : ℂ × ℝ => bubbleInvariantDenominator a b p.1 p.2) := by
    unfold bubbleInvariantDenominator unequalBubbleDenominator
    fun_prop
  have hG : ContinuousOn (fun p : ℂ × ℝ => G p.1 p.2) (B ×ˢ Icc 0 1) :=
    hNum.continuousOn.div hDen.continuousOn (fun p hp => (Complex.mem_slitPlane_iff_arg.mp
      (bubble_invariant_denominator_slit ha hb (hB hp.1) hp.2)).2)
  have hCompact : IsCompact (B ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z (r / 2)).prod isCompact_Icc
  obtain ⟨p, _, hmax⟩ := hCompact.exists_isMaxOn ⟨(z, 0), hzB, by simp⟩ hG.norm
  have hGz : ContinuousOn (G z) (Icc 0 1) := by
    have hPair : Continuous (fun x : ℝ => (z, x)) := continuous_const.prodMk continuous_id
    have hMaps : MapsTo (fun x : ℝ => (z, x)) (Icc 0 1) (B ×ˢ Icc 0 1) :=
      fun x hx => ⟨hzB, hx⟩
    simpa only [Function.comp_def] using hG.comp hPair.continuousOn hMaps
  have hD (w : ℂ) (hw : w ∈ B) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun y => F y x) (G w x) w := by
    let q : ℂ := ((x * (1 - x) : ℝ) : ℂ)
    have hD : HasDerivAt (fun y => bubbleInvariantDenominator a b y x) (-q) w :=
      ((hasDerivAt_const w ((unequalBubbleDenominator a b 0 x : ℝ) : ℂ)).fun_sub
        ((hasDerivAt_id' w).mul_const q)).congr_deriv (by simp)
    exact hD.clog (bubble_invariant_denominator_slit ha hb (hB hw) hx)
  have hDom : ∀ᵐ x ∂μ, ∀ w ∈ B, ‖G w x‖ ≤ ‖G p.1 p.2‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with x hx
    have h : ∀ v ∈ B ×ˢ Icc 0 1, ‖G v.1 v.2‖ ≤ ‖G p.1 p.2‖ :=
      Filter.eventually_principal.mp hmax
    exact fun w hw => h (w, x) ⟨hw, hx⟩
  have hAeD : ∀ᵐ x ∂μ, ∀ w ∈ B, HasDerivAt (fun y => F y x) (G w x) w := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with x hx
    exact fun w hw => hD w hw x hx
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc 0 1
  have hMeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    Filter.Eventually.mono hBN fun w hw => (hC w hw).aestronglyMeasurable measurableSet_Icc
  have hBound : Integrable (fun _ : ℝ => ‖G p.1 p.2‖) μ := integrable_const _
  have hIntegral : HasDerivAt (fun w => ∫ x, F w x ∂μ) (∫ x, G z x ∂μ) z :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hBN hMeas
      (hC z hzB).integrableOn_Icc (hGz.aestronglyMeasurable measurableSet_Icc)
      hDom hBound hAeD).2
  exact hIntegral.differentiableAt.differentiableWithinAt

private noncomputable def bubble_log_jump (y ε : ℝ) : ℂ :=
  Complex.log ((y : ℂ) - (ε : ℂ) * I) - Complex.log ((y : ℂ) - ((-ε : ℝ) : ℂ) * I)

private theorem bubble_log_jump_bound (y ε : ℝ) (hε : 0 < ε) :
    ‖bubble_log_jump y ε‖ ≤ 2 * Real.pi := by
  rw [bubble_log_jump, unequal_bubble_log_jump y ε hε, norm_mul, norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num
  exact Complex.abs_arg_le_pi _

private theorem bubble_invariant_log_cut (a b s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun ε : ℝ =>
      bubbleInvariantLog a b (⟨s, ε⟩ : ℂ) - bubbleInvariantLog a b (⟨s, -ε⟩ : ℂ))
      (𝓝[>] 0) (𝓝 (unequalBubbleDiscLimit a b s)) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let y := unequalBubbleDenominator a b s
  let q (x : ℝ) := x * (1 - x)
  let J (ε x : ℝ) := bubble_log_jump (y x) (ε * q x)
  let R (ε x : ℝ) := bubble_log_jump (y x) ε
  have hAvoid (e : ℝ) : ∀ᵐ x ∂μ, x ≠ e := ae_restrict_of_ae (by rw [ae_iff]; simp)
  have hInside : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hq : ∀ᵐ x ∂μ, 0 < q x := by
    filter_upwards [hInside, hAvoid 0, hAvoid 1] with x hx hx0 hx1
    exact mul_pos (lt_of_le_of_ne hx.1 hx0.symm) (sub_pos.mpr (lt_of_le_of_ne hx.2 hx1))
  have hy : ∀ᵐ x ∂μ, y x ≠ 0 := by
    by_cases hs : (a + b) ^ 2 < s
    · filter_upwards [hAvoid (unequalBubbleRootLow a b s), hAvoid (unequalBubbleRootHigh a b s)]
        with x hx₁ hx₂
      rw [show y x = unequalBubbleDenominator a b s x from rfl,
        unequal_bubble_denominator_factor a b s ha hb hs]
      exact mul_ne_zero ((sq_nonneg _).trans_lt hs).ne'
        (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))
    · filter_upwards [hInside, hAvoid (b / (a + b))] with x hx hx₀
      exact (unequal_bubble_denominator_pos_below a b s ha hb (le_of_not_gt hs) x hx hx₀).ne'
  have hJR : Tendsto (fun ε : ℝ => ∫ x, J ε x - R ε x ∂μ) (𝓝[>] 0) (𝓝 0) := by
    rw [← integral_zero ℝ ℂ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * Real.pi)
    · have hMeas (f : ℝ → ℝ) (hf : Measurable f) :
          Measurable (fun x => bubble_log_jump (y x) (f x)) := by
        have hyCont : Continuous y := by
          unfold y unequalBubbleDenominator
          fun_prop
        unfold bubble_log_jump
        exact (Complex.measurable_log.comp (by fun_prop)).sub
          (Complex.measurable_log.comp (by fun_prop))
      exact Eventually.of_forall fun ε =>
        ((hMeas _ (by dsimp [q]; fun_prop)).sub (hMeas _ measurable_const)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hq] with x hx
      have hJ := bubble_log_jump_bound (y x) (ε * q x) (mul_pos (mem_Ioi.mp hε) hx)
      have hR := bubble_log_jump_bound (y x) ε (mem_Ioi.mp hε)
      exact (norm_sub_le _ _).trans (show ‖J ε x‖ + ‖R ε x‖ ≤ 4 * Real.pi by
        change ‖bubble_log_jump (y x) (ε * q x)‖ + ‖bubble_log_jump (y x) ε‖ ≤ _
        linarith)
    · exact integrable_const _
    · filter_upwards [hq, hy] with x hx hyx
      have hScale : Tendsto (fun ε : ℝ => ε * q x) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hId : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using hId.mul_const (q x)
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact mem_Ioi.mpr (mul_pos (mem_Ioi.mp hε) hx)
      have h := unequal_bubble_log_jump_tendsto (y x) hyx
      simpa only [J, R, bubble_log_jump, Function.comp_def, sub_self] using (h.comp hScale).sub h
  have hSum := hJR.add (unequal_bubble_disc_tendsto a b s ha hb)
  rw [zero_add] at hSum
  refine hSum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := mem_Ioi.mp hε
  have hLog (t : ℝ) (ht : t ≠ 0) :
      Integrable (fun x => Complex.log (bubbleInvariantDenominator a b (⟨s, t⟩ : ℂ) x)) μ :=
    (bubble_invariant_continuousOn_log ha hb (Or.inr ht)).integrableOn_Icc
  have hReg (t : ℝ) (ht : t ≠ 0) :
      Integrable (fun x => Complex.log ((y x : ℂ) - (t : ℂ) * I)) μ := by
    apply ContinuousOn.integrableOn_Icc
    have hC : Continuous (fun x => (y x : ℂ) - (t : ℂ) * I) := by
      unfold y unequalBubbleDenominator
      fun_prop
    exact hC.continuousOn.clog (fun x _ =>
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa [Complex.mul_im] using neg_ne_zero.mpr ht)))
  have hεne := hεpos.ne'
  have hεneg := neg_ne_zero.mpr hεne
  have hJ : Integrable (J ε) μ := by
    refine ((hLog ε hεne).sub (hLog (-ε) hεneg)).congr (ae_of_all μ fun x => ?_)
    simp only [Pi.sub_apply, bubble_invariant_denominator_edge, J, y, q, bubble_log_jump, neg_mul]
  have hR : Integrable (R ε) μ := (hReg ε hεne).sub (hReg (-ε) hεneg)
  have eqR : unequalBubbleJump a b s ε = ∫ x, R ε x ∂μ := by
    unfold unequalBubbleJump unequalBubbleParam
    rw [← integral_sub (hReg ε hεne) (hReg (-ε) hεneg)]
    rfl
  have eqJ : bubbleInvariantLog a b (⟨s, ε⟩ : ℂ) -
      bubbleInvariantLog a b (⟨s, -ε⟩ : ℂ) = ∫ x, J ε x ∂μ := by
    unfold bubbleInvariantLog
    rw [← integral_sub (hLog ε hεne) (hLog (-ε) hεneg)]
    apply integral_congr_ae (ae_of_all μ fun x => ?_)
    simp only [bubble_invariant_denominator_edge, J, y, q, bubble_log_jump, neg_mul]
  rw [eqJ, eqR, integral_sub hJ hR, sub_add_cancel]

/-- The Euclidean momentum integral fixes the spacelike values of the extension. -/
theorem euclidean_bubble_pv_analytic_spacelike (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) (p : EuclideanSpace ℝ (Fin 4)) :
    euclideanBubblePVAnalytic a b M ((-‖p‖ ^ 2 : ℝ) : ℂ) =
      ((∫ ℓ, euclideanBubblePV a b M p ℓ : ℝ) : ℂ) := by
  rw [← (euclidean_bubble_cut a b M ha hb hM).1 p]
  have hLog (a b s : ℝ) : bubbleInvariantLog a b (s : ℂ) = unequalBubbleParam a b s 0 := by
    unfold bubbleInvariantLog unequalBubbleParam
    apply setIntegral_congr_fun measurableSet_Icc
    intro x _
    change Complex.log (bubbleInvariantDenominator a b (⟨s, 0⟩ : ℂ) x) = _
    rw [bubble_invariant_denominator_edge, zero_mul]
  simp only [euclideanBubblePVAnalytic, pvBubbleParam, hLog]

/-- Holomorphy holds off the ray beginning at the first normal threshold. -/
theorem euclidean_bubble_pv_analytic_holomorphic (a b M : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    DifferentiableOn ℂ (euclideanBubblePVAnalytic a b M)
      {z | z.re < min ((a + b) ^ 2) ((M + M) ^ 2) ∨ z.im ≠ 0} := by
  have hReg := (bubble_invariant_log_holomorphic M M hM hM).mono
    (show {z : ℂ | z.re < min ((a + b) ^ 2) ((M + M) ^ 2) ∨ z.im ≠ 0} ⊆ _ from
      fun z hz => hz.imp (fun h => h.trans_le (min_le_right _ _)) id)
  have hPhysical := (bubble_invariant_log_holomorphic a b ha hb).mono
    (show {z : ℂ | z.re < min ((a + b) ^ 2) ((M + M) ^ 2) ∨ z.im ≠ 0} ⊆ _ from
      fun z hz => hz.imp (fun h => h.trans_le (min_le_left _ _)) id)
  exact (hReg.sub hPhysical).const_mul _

/-- The genuine invariant-edge jump includes the regulator cut when present. -/
theorem euclidean_bubble_pv_invariant_jump (a b M s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hM : 0 < M) :
    Tendsto (fun ε : ℝ =>
      euclideanBubblePVAnalytic a b M (⟨s, ε⟩ : ℂ) -
        euclideanBubblePVAnalytic a b M (⟨s, -ε⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) ^ 2 *
        (unequalBubbleDiscLimit M M s - unequalBubbleDiscLimit a b s))) := by
  have h := ((bubble_invariant_log_cut M M s hM hM).sub
    (bubble_invariant_log_cut a b s ha hb)).const_mul ((Real.pi : ℂ) ^ 2)
  refine h.congr fun ε => ?_
  unfold euclideanBubblePVAnalytic
  ring

end Coelestis.QuantumFieldTheory
