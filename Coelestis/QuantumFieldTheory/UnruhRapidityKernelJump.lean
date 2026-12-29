import Coelestis.QuantumFieldTheory.UnruhDoublePoleJump
import Coelestis.QuantumFieldTheory.UnruhRapidityPoleSubtraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distributional jump of the accelerated rapidity kernel (QF-24)

For the prescribed four-dimensional massless scalar two-point kernel in
rapidity coordinates, subtract the inverse-square pole. The remaining
function extends continuously across the real axis, so its two regulated
pairings have the same limit for compactly supported C¹ test functions.
The pure inverse-square pole supplies the derivative of the Dirac delta.

This result concerns the difference of regulated boundary pairings. The
separate edge distributions, the normalization in proper time, and the
wedge-algebra KMS claim are outside its scope. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

private theorem exists_continuous_rapidity_remainder :
    ∃ R : ℂ → ℂ, Continuous R ∧ ∀ z : ℂ, |z.im| ≤ 1 → z ≠ 0 →
      unruhRapidityKernel z = (z⁻¹) ^ 2 + R z := by
  obtain ⟨r, hr, hLoc⟩ := unruh_rapidity_holomorphic_remainder
  let g (z : ℂ) := if z = 0 then r 0 else unruhRapidityKernel z - (z⁻¹) ^ 2
  have hAt (z : ℂ) (hz : |z.im| < 2 * Real.pi) : ContinuousAt g z := by
    by_cases hZero : z = 0
    · subst z
      apply hr.continuousAt.congr_of_eventuallyEq
      filter_upwards [hLoc] with w hw
      by_cases hw0 : w = 0
      · simp [g, hw0]
      · simp [g, hw0, hw hw0, inv_pow, one_div]
    · have hExp : Complex.exp z ≠ 1 := by
        intro he
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
        have hNe : n ≠ 0 := by
          intro hn0
          exact hZero (by simpa [hn0] using hn)
        have hIm : z.im = (n : ℝ) * (2 * Real.pi) := by
          simpa [Complex.mul_im] using congrArg Complex.im hn
        have hAbs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hNe
        rw [hIm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hz
        exact (not_lt_of_ge (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hAbs (by positivity : 0 ≤ 2 * Real.pi))) hz
      have hKernel : ContinuousAt unruhRapidityKernel z := by
        unfold unruhRapidityKernel
        exact Complex.continuous_exp.continuousAt.div
          ((Complex.continuous_exp.continuousAt.sub continuousAt_const).pow 2)
          (pow_ne_zero _ (sub_ne_zero.mpr hExp))
      have hInv : ContinuousAt (fun w : ℂ => (w⁻¹) ^ 2) z :=
        (continuousAt_id.inv₀ hZero).pow 2
      apply (hKernel.sub hInv).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.eventually_ne hZero] with w hw
      change w ≠ 0 at hw
      simp [g, hw]
  let clip (y : ℝ) := max (-1) (min 1 y)
  let q (z : ℂ) := (z.re : ℂ) + (clip z.im : ℂ) * Complex.I
  have hq : Continuous q := by
    have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
    exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp (hclip.comp Complex.continuous_im)).mul_const _)
  have hBand (z : ℂ) : |(q z).im| ≤ 1 := by
    have hc1 : -1 ≤ clip z.im := le_max_left _ _
    have hc2 : clip z.im ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    simpa [q, Complex.mul_im] using (abs_le.mpr ⟨hc1, hc2⟩ : |clip z.im| ≤ 1)
  refine ⟨g ∘ q, continuous_iff_continuousAt.mpr fun z =>
    (hAt (q z) ((hBand z).trans_lt (by linarith [Real.pi_gt_three]))).comp hq.continuousAt,
    fun z hz hz0 => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have he : q z = z := by
    apply Complex.ext <;> simp [q, clip, min_eq_right hu, max_eq_right hl,
      Complex.mul_im, Complex.mul_re]
  rw [Function.comp_apply, he]
  simp only [g, if_neg hz0]
  ring

theorem unruh_rapidity_kernel_jump (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hCompact : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      (unruhRapidityKernel ((x : ℂ) + (ε : ℂ) * Complex.I) -
        unruhRapidityKernel ((x : ℂ) - (ε : ℂ) * Complex.I)) * (φ x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * deriv φ 0) : ℂ) * Complex.I)) := by
  obtain ⟨R, hR, hSubtract⟩ := exists_continuous_rapidity_remainder
  let p (ε x : ℝ) : ℂ :=
    ((((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) ^ 2 -
      (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) ^ 2) * (φ x : ℂ)
  let r (ε x : ℝ) : ℂ :=
    (R ((x : ℂ) + (ε : ℂ) * Complex.I) - R ((x : ℂ) - (ε : ℂ) * Complex.I)) * (φ x : ℂ)
  have hr : Continuous (Function.uncurry r) := by
    have hPlus : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) + (q.1 : ℂ) * Complex.I) := by fun_prop
    have hMinus : Continuous (fun q : ℝ × ℝ => (q.2 : ℂ) - (q.1 : ℂ) * Complex.I) := by fun_prop
    exact ((hR.comp hPlus).sub (hR.comp hMinus)).mul
      (Complex.continuous_ofReal.comp (hφ.continuous.comp continuous_snd))
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (show IsCompact (tsupport φ) from hCompact).isBounded
  let L : ℝ := max B 0
  have hL : -(L : ℝ) ≤ L := by dsimp [L]; linarith [le_max_right B 0]
  have hInterval (ε : ℝ) : (∫ x, r ε x) = ∫ x in -L..L, r ε x := by
    rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxSupport : x ∉ tsupport φ := by
      intro hs
      have hxNorm : |x| ≤ L :=
        (by simpa only [Real.norm_eq_abs] using hB x hs : |x| ≤ B).trans (le_max_left _ _)
      exact hx (abs_le.mp hxNorm)
    simp [r, image_eq_zero_of_notMem_tsupport hxSupport]
  have hRLimit : Tendsto (fun ε : ℝ => ∫ x, r ε x) (𝓝[>] 0) (𝓝 0) := by
    have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hr (-L) L
    have h0 : (∫ x in -L..L, r 0 x) = 0 := by simp [r]
    have h : Tendsto (fun ε : ℝ => ∫ x in -L..L, r ε x) (𝓝 0)
        (𝓝 (∫ x in -L..L, r 0 x)) := hc.continuousAt
    rw [h0] at h
    simpa only [← hInterval] using h.mono_left nhdsWithin_le_nhds
  have hPLimit := unruh_double_pole_jump φ hφ hCompact
  have hSum := hPLimit.add hRLimit
  simp only [add_zero] at hSum
  refine hSum.congr' ?_
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hSmall] with ε (hε : 0 < ε) hε1
  have hφC : Continuous (fun x : ℝ => (φ x : ℂ)) :=
    Complex.continuous_ofReal.comp hφ.continuous
  have hSuppC : HasCompactSupport (fun x : ℝ => (φ x : ℂ)) :=
    hCompact.comp_left Complex.ofReal_zero
  have hPos (x : ℝ) : (x : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := by
    intro h
    exact hε.ne' (by simpa [Complex.mul_im] using congrArg Complex.im h)
  have hNeg (x : ℝ) : (x : ℂ) - (ε : ℂ) * Complex.I ≠ 0 := by
    intro h
    exact hε.ne' (neg_eq_zero.mp (by simpa [Complex.mul_im] using congrArg Complex.im h))
  have hPlus : Continuous (fun x : ℝ => (x : ℂ) + (ε : ℂ) * Complex.I) := by fun_prop
  have hMinus : Continuous (fun x : ℝ => (x : ℂ) - (ε : ℂ) * Complex.I) := by fun_prop
  have hPCont : Continuous (p ε) :=
    (((hPlus.inv₀ hPos).pow 2).sub ((hMinus.inv₀ hNeg).pow 2)).mul hφC
  have hRCont : Continuous (r ε) := ((hR.comp hPlus).sub (hR.comp hMinus)).mul hφC
  have hPI : Integrable (p ε) := hPCont.integrable_of_hasCompactSupport hSuppC.mul_left
  have hRI : Integrable (r ε) := hRCont.integrable_of_hasCompactSupport hSuppC.mul_left
  change (∫ x, p ε x) + (∫ x, r ε x) = _
  rw [← integral_add hPI hRI]
  apply integral_congr_ae
  filter_upwards [] with x
  have hp : |((x : ℂ) + (ε : ℂ) * Complex.I).im| ≤ 1 := by
    simpa [Complex.mul_im, abs_of_pos hε] using hε1.le
  have hm : |((x : ℂ) - (ε : ℂ) * Complex.I).im| ≤ 1 := by
    simpa [Complex.mul_im, abs_of_pos hε] using hε1.le
  rw [hSubtract _ hp (hPos x), hSubtract _ hm (hNeg x)]
  dsimp [p, r]
  ring

end Coelestis.QuantumFieldTheory
