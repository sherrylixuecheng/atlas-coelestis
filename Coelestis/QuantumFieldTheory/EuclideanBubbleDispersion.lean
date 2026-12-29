import Coelestis.QuantumFieldTheory.EuclideanBubbleJointBoundary
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Once-subtracted spacelike dispersion relation for the unequal-mass bubble (QF-32)

For positive internal masses, the physical cut weight is the length of the
set of Feynman parameters on which the real denominator is negative. The
weight vanishes up through the normal threshold and gives the physical
jump in the normalization inherited from the four-dimensional Euclidean
bubble.

For nonnegative t, the zero-momentum-subtracted bubble at invariant −t
is the cut-weight integral against the once-subtracted dispersion kernel.
Tonelli's integrability argument permits exchange of the spectral
parameter and the Feynman parameter. At a fixed Feynman parameter, the
spectral half-line integral is the logarithm of the shifted denominator
over the zero-momentum denominator. This establishes the spacelike
representation. Continuation of the dispersion integral to the cut and
other loop graphs are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The dimensionless cut weight as a function of the squared invariant. -/
noncomputable def unequalBubbleCutWeight (a b w : ℝ) : ℝ :=
  if (a + b) ^ 2 < w then
    Real.sqrt (unequalBubbleKallen w (a ^ 2) (b ^ 2)) / w
  else 0

private theorem dispersion_den_square (a b w x : ℝ) :
    unequalBubbleDenominator a b w x =
      (x * a - (1 - x) * b) ^ 2 + (x * (1 - x)) * ((a + b) ^ 2 - w) := by
  unfold unequalBubbleDenominator
  ring

/-- The physical cut weight is the measure of the negative-denominator
parameters, and fixes the normalization of the actual bubble jump. -/
theorem unequal_bubble_cut_weight_measure (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {x | unequalBubbleDenominator a b w x < 0} =
      unequalBubbleCutWeight a b w ∧
    euclideanBubblePhysicalJump a b w =
      ((2 * Real.pi ^ 3 * unequalBubbleCutWeight a b w : ℝ) : ℂ) * I := by
  constructor
  · have hMeas : MeasurableSet {x | unequalBubbleDenominator a b w x < 0} := by
      have hC : Continuous (unequalBubbleDenominator a b w) := by
        unfold unequalBubbleDenominator
        fun_prop
      exact measurableSet_lt hC.measurable measurable_const
    rw [measureReal_restrict_apply hMeas]
    by_cases hw : (a + b) ^ 2 < w
    · have hRoots := unequal_bubble_roots a b w ha hb hw
      have hSet : {x | unequalBubbleDenominator a b w x < 0} =
          Ioo (unequalBubbleRootLow a b w) (unequalBubbleRootHigh a b w) :=
        Set.ext (unequal_bubble_denominator_neg_iff a b w ha hb hw)
      have hSub : Ioo (unequalBubbleRootLow a b w) (unequalBubbleRootHigh a b w) ⊆
          Icc (0 : ℝ) 1 := by
        intro x hx
        exact ⟨(hRoots.1.trans hx.1).le, (hx.2.trans hRoots.2.2.1).le⟩
      rw [hSet, inter_eq_left.mpr hSub, Real.volume_real_Ioo_of_le hRoots.2.1.le,
        hRoots.2.2.2, unequalBubbleCutWeight, ite_eq_left hw]
    · have hEmpty : {x | unequalBubbleDenominator a b w x < 0} ∩ Icc (0 : ℝ) 1 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hNeg, hx⟩
        change unequalBubbleDenominator a b w x < 0 at hNeg
        rw [dispersion_den_square] at hNeg
        have hq : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
        exact hNeg.not_ge (add_nonneg (sq_nonneg _) (mul_nonneg hq (sub_nonneg.mpr (le_of_not_gt hw))))
      rw [hEmpty, measureReal_empty, unequalBubbleCutWeight, ite_eq_right hw]
  · unfold euclideanBubblePhysicalJump unequalBubbleDiscLimit unequalBubbleCutWeight
    by_cases hw : (a + b) ^ 2 < w
    · rw [ite_eq_right (not_le_of_gt hw), ite_eq_left hw]
      push_cast
      ring
    · rw [ite_eq_left (le_of_not_gt hw), ite_eq_right hw]
      simp

private theorem dispersion_kernel_Ioi (t k : ℝ) (ht : 0 ≤ t) (hk : 0 < k) :
    IntegrableOn (fun w : ℝ => t / (w * (w + t))) (Ioi k) ∧
    (∫ w in Ioi k, t / (w * (w + t))) = Real.log ((k + t) / k) := by
  let F (w : ℝ) := Real.log (w / (w + t))
  have hD (w : ℝ) (hw : w ∈ Ici k) :
      HasDerivAt F (t / (w * (w + t))) w := by
    have hw₀ : 0 < w := hk.trans_le hw
    have hwt : 0 < w + t := add_pos_of_pos_of_nonneg hw₀ ht
    have h := ((hasDerivAt_id w).div ((hasDerivAt_id w).add_const t) hwt.ne').log
      (div_ne_zero hw₀.ne' hwt.ne')
    refine h.congr_deriv ?_
    simp only [Pi.div_apply, id_eq]
    field_simp
    ring
  have hAt : Tendsto (fun w : ℝ => w + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_id
  have hRatio : Tendsto (fun w : ℝ => w / (w + t)) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := -t)).div_atTop hAt).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hwt : 0 < w + t := add_pos_of_pos_of_nonneg hw ht
    field_simp
    ring
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [F, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hRatio
  have hNonneg (w : ℝ) (hw : w ∈ Ioi k) : 0 ≤ t / (w * (w + t)) := by
    have hw₀ : 0 < w := hk.trans hw
    exact div_nonneg ht (mul_nonneg hw₀.le (add_nonneg hw₀.le ht))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hNonneg hF, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hNonneg hF, zero_sub]
  change -Real.log (k / (k + t)) = _
  rw [← Real.log_inv, inv_div]

private theorem dispersion_den_zero_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < unequalBubbleDenominator a b 0 x := by
  unfold unequalBubbleDenominator
  rw [mul_zero, sub_zero]
  rcases hx.1.eq_or_lt with hx₀ | hx₀
  · simpa [hx₀.symm] using sq_pos_of_pos hb
  · exact add_pos_of_pos_of_nonneg (mul_pos hx₀ (sq_pos_of_pos ha))
      (mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg b))

private theorem dispersion_integral_log (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    let K (w : ℝ) := t / (w * (w + t))
    let r := (a + b) ^ 2
    IntegrableOn (fun w => unequalBubbleCutWeight a b w * K w) (Ioi r) ∧
    (∫ w in Ioi r, unequalBubbleCutWeight a b w * K w) =
      ∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b (-t) x /
        unequalBubbleDenominator a b 0 x) := by
  dsimp only
  let K (w : ℝ) := t / (w * (w + t))
  let r := (a + b) ^ 2
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let ν := volume.restrict (Ioi r)
  let _ : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Icc 0 1
  let F (x w : ℝ) := if unequalBubbleDenominator a b w x < 0 then K w else 0
  have hMeas : MeasurableSet {p : ℝ × ℝ | unequalBubbleDenominator a b p.2 p.1 < 0} := by
    have hC : Continuous (fun p : ℝ × ℝ => unequalBubbleDenominator a b p.2 p.1) := by
      unfold unequalBubbleDenominator
      fun_prop
    exact measurableSet_lt hC.measurable measurable_const
  have hK : Integrable K ν := (dispersion_kernel_Ioi t r ht (by dsimp [r]; positivity)).1
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    have h := (hK.comp_snd μ).indicator hMeas
    exact h.congr (ae_of_all _ fun p => by
      simp only [Function.uncurry, Set.indicator, Set.mem_ofPred_eq, F])
  have hW (w : ℝ) : (∫ x, F x w ∂μ) = unequalBubbleCutWeight a b w * K w := by
    have hSet : MeasurableSet {x | unequalBubbleDenominator a b w x < 0} := by
      have hC : Continuous (unequalBubbleDenominator a b w) := by
        unfold unequalBubbleDenominator
        fun_prop
      exact measurableSet_lt hC.measurable measurable_const
    have hp : (fun x => F x w) =
        {x | unequalBubbleDenominator a b w x < 0}.indicator (fun _ => K w) := by
      funext x
      simp only [Set.indicator, Set.mem_ofPred_eq, F]
    rw [hp, integral_indicator_const _ hSet, smul_eq_mul]
    rw [(unequal_bubble_cut_weight_measure a b w ha hb).1]
  have hX (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      (∫ w, F x w ∂ν) = Real.log (unequalBubbleDenominator a b (-t) x /
        unequalBubbleDenominator a b 0 x) := by
    let q := x * (1 - x)
    let d := unequalBubbleDenominator a b 0 x
    let k := d / q
    have hq : 0 < q := mul_pos hx.1 (sub_pos.mpr hx.2)
    have hd : 0 < d := dispersion_den_zero_pos a b ha hb x ⟨hx.1.le, hx.2.le⟩
    have hk : 0 < k := div_pos hd hq
    have hThreshold : r ≤ k := by
      apply (le_div_iff₀ hq).mpr
      have h := dispersion_den_square a b 0 x
      dsimp [d, q, r] at *
      rw [sub_zero] at h
      linarith [sq_nonneg (x * a - (1 - x) * b)]
    have hD (w : ℝ) : unequalBubbleDenominator a b w x = d - q * w := by
      dsimp [d, q]
      unfold unequalBubbleDenominator
      ring
    have hSet : {w | unequalBubbleDenominator a b w x < 0} = Ioi k := by
      ext w
      change unequalBubbleDenominator a b w x < 0 ↔ k < w
      rw [hD, show k = d / q by rfl, div_lt_iff₀ hq]
      rw [sub_neg, mul_comm q w]
    have hFslice : (F x) = (Ioi k).indicator K := by
      funext w
      have hi : unequalBubbleDenominator a b w x < 0 ↔ w ∈ Ioi k := by
        rw [← hSet]
        rfl
      simp only [F, Set.indicator, hi]
    rw [hFslice, integral_indicator measurableSet_Ioi]
    change (∫ w in Ioi k, K w ∂volume.restrict (Ioi r)) = _
    rw [Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hThreshold), (dispersion_kernel_Ioi t k ht hk).2]
    congr 1
    change (k + t) / k = unequalBubbleDenominator a b (-t) x / d
    rw [hD]
    dsimp only [k]
    field_simp [hq.ne', hd.ne']
    ring
  have hInterior : ∀ᵐ x ∂μ, x ∈ Ioo (0 : ℝ) 1 := by
    dsimp [μ]
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  refine ⟨hF.integral_prod_right.congr (ae_of_all _ hW), ?_⟩
  calc
    (∫ w, unequalBubbleCutWeight a b w * K w ∂ν) =
        ∫ w, ∫ x, F x w ∂μ ∂ν := integral_congr_ae (ae_of_all _ fun w => (hW w).symm)
    _ = ∫ x, ∫ w, F x w ∂ν ∂μ := (integral_integral_swap hF).symm
    _ = _ := integral_congr_ae (hInterior.mono hX)

private theorem dispersion_complex_log (a b s : ℝ)
    (hPos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator a b s x) :
    bubbleInvariantLog a b (s : ℂ) =
      ((∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b s x) : ℝ) : ℂ) := by
  unfold bubbleInvariantLog
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hD : bubbleInvariantDenominator a b (s : ℂ) x =
      (unequalBubbleDenominator a b s x : ℂ) := by
    simp only [bubbleInvariantDenominator, unequalBubbleDenominator, Complex.ofReal_sub,
      Complex.ofReal_mul, mul_zero, sub_zero]
    ring
  change Complex.log (bubbleInvariantDenominator a b (s : ℂ) x) =
    (Real.log (unequalBubbleDenominator a b s x) : ℂ)
  rw [hD, Complex.ofReal_log (hPos x hx).le]

/-- The absolutely integrable once-subtracted physical dispersion integral
equals the actual zero-subtracted bubble on the spacelike ray. -/
theorem euclidean_bubble_spacelike_once_subtracted_dispersion (a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    let F (w : ℝ) := unequalBubbleCutWeight a b w * (t / (w * (w + t)))
    IntegrableOn F (Ioi ((a + b) ^ 2)) ∧
    euclideanBubbleZeroSubtracted a b ((-t : ℝ) : ℂ) =
      -((Real.pi : ℂ) ^ 2 * ((∫ w in Ioi ((a + b) ^ 2), F w : ℝ) : ℂ)) := by
  have hDisp := dispersion_integral_log a b t ha hb ht
  dsimp only at hDisp ⊢
  refine ⟨hDisp.1, ?_⟩
  have hPos0 := dispersion_den_zero_pos a b ha hb
  have hPos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < unequalBubbleDenominator a b (-t) x := by
    have hEq : unequalBubbleDenominator a b (-t) x =
        unequalBubbleDenominator a b 0 x + (x * (1 - x)) * t := by
      unfold unequalBubbleDenominator
      ring
    rw [hEq]
    exact add_pos_of_pos_of_nonneg (hPos0 x hx)
      (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) ht)
  have hInt (s : ℝ) (hs : ∀ x ∈ Icc (0 : ℝ) 1, 0 < unequalBubbleDenominator a b s x) :
      IntegrableOn (fun x => Real.log (unequalBubbleDenominator a b s x)) (Icc (0 : ℝ) 1) := by
    have hc : Continuous (unequalBubbleDenominator a b s) := by
      unfold unequalBubbleDenominator
      fun_prop
    exact (hc.continuousOn.log (fun x hx => (hs x hx).ne')).integrableOn_Icc
  have hLog : (∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b (-t) x /
        unequalBubbleDenominator a b 0 x)) =
      (∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b (-t) x)) -
        (∫ x in Icc (0 : ℝ) 1, Real.log (unequalBubbleDenominator a b 0 x)) := by
    rw [← integral_sub (hInt (-t) hPos) (hInt 0 hPos0)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact Real.log_div (hPos x hx).ne' (hPos0 x hx).ne'
  unfold euclideanBubbleZeroSubtracted
  have hZero := dispersion_complex_log a b 0 hPos0
  rw [Complex.ofReal_zero] at hZero
  rw [hZero, dispersion_complex_log a b (-t) hPos, hDisp.2, hLog, Complex.ofReal_sub]
  ring

end Coelestis.QuantumFieldTheory
