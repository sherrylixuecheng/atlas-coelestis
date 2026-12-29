import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# AM-82.1 · Continuity does not ensure a finite Cauchy boundary value

The strictly positive density below is continuous on the real line. On the symmetric
band `[-1, 1]` the constant part cancels in the real Cauchy integral at zero. The
one-sided logarithmic increment gives an unbounded negative real part as the
imaginary regulator decreases to zero.

This is a counterexample to dropping the integrable-secant hypothesis from
`fano_band_boundary_dini` while retaining only continuity. The density difference
is one-sided, so the symmetry of the band alone does not remove the singularity.

Catalogue: AM-82.1 (counterexample to a strengthening of AM-28). Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- Positive density with a one-sided logarithmic increment at zero. -/
noncomputable def fanoLogCuspDensity (u : ℝ) : ℝ :=
  if 0 < u then 1 + (1 - Real.log (min u 1))⁻¹ else 1

private lemma one_sub_log_pos {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < 1 - Real.log u :=
  sub_pos.mpr ((Real.log_nonpos hu.le hu1).trans_lt zero_lt_one)

private lemma cusp_inner_tendsto :
    Tendsto (fun u : ℝ => 1 - Real.log u) (𝓝[>] 0) atTop := by
  have hlog := tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  simpa only [sub_eq_add_neg, Function.comp_apply] using
    tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) 1 hlog

private lemma fano_cusp_continuous : Continuous fanoLogCuspDensity := by
  apply continuous_iff_continuousAt.mpr
  intro u
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have hnear : ∀ᶠ v in 𝓝 u, v < 0 := Iio_mem_nhds hu
    have hConst : ContinuousAt (fun _ : ℝ => (1 : ℝ)) u := continuousAt_const
    exact hConst.congr (hnear.mono (fun v hv => by
      simp [fanoLogCuspDensity, not_lt_of_ge hv.le]))
  · subst u
    have hzero : fanoLogCuspDensity 0 = 1 := by simp [fanoLogCuspDensity]
    rw [ContinuousAt, hzero]
    have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := Iic_union_Ioi
    rw [← nhdsWithin_univ, ← hunion, nhdsWithin_union, tendsto_sup]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with v hv
      simp [fanoLogCuspDensity, not_lt_of_ge (mem_Iic.mp hv)]
    · have hInv := tendsto_inv_atTop_zero.comp cusp_inner_tendsto
      have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
      have hRight : Tendsto (fun v : ℝ => 1 + (1 - Real.log v)⁻¹)
          (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_apply, add_zero] using (hConst.add hInv)
      apply hRight.congr'
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
        with v hv0 hv1
      simp only [mem_Ioi, mem_Iio] at hv0 hv1
      simp [fanoLogCuspDensity, hv0, min_eq_left hv1.le]
  · have hmin : 0 < min u 1 := lt_min hu zero_lt_one
    have hMinAt : ContinuousAt (fun v : ℝ => min v 1) u :=
      (continuous_id.min continuous_const).continuousAt
    have hLog : ContinuousAt (fun v : ℝ => Real.log (min v 1)) u :=
      hMinAt.log hmin.ne'
    have hInner : ContinuousAt (fun v : ℝ => 1 - Real.log (min v 1)) u :=
      continuousAt_const.sub hLog
    have hInv := hInner.inv₀ (one_sub_log_pos hmin (min_le_right u 1)).ne'
    have hPos : ContinuousAt (fun v : ℝ => 1 + (1 - Real.log (min v 1))⁻¹) u :=
      continuousAt_const.add hInv
    have hNear : ∀ᶠ v in 𝓝 u, 0 < v := Ioi_mem_nhds hu
    exact hPos.congr (hNear.mono (fun v hv => by simp [fanoLogCuspDensity, hv]))

private lemma fano_cusp_pos (u : ℝ) : 0 < fanoLogCuspDensity u := by
  by_cases hu : 0 < u
  · simp only [fanoLogCuspDensity, ite_eq_left hu]
    exact add_pos zero_lt_one (inv_pos.mpr
      (one_sub_log_pos (lt_min hu zero_lt_one) (min_le_right u 1)))
  · simp [fanoLogCuspDensity, hu]

/-- Fold the real integral onto the right half of the band, cancelling the constant density. -/
private lemma fano_cusp_fold (r : ℝ) (hr : 0 < r) :
    (∫ u in (-1 : ℝ)..1, (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u)).re =
      -(∫ u in (0 : ℝ)..1, (fanoLogCuspDensity u - 1) * u / (u ^ 2 + r ^ 2)) := by
  let kernel (u : ℝ) : ℂ := (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u)
  have hDen (u : ℝ) : (r : ℂ) * I - (u : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    exact hr.ne' him
  have hC : Continuous kernel :=
    (Complex.continuous_ofReal.comp fano_cusp_continuous).div
      (continuous_const.sub Complex.continuous_ofReal) hDen
  have hRe (u : ℝ) : (kernel u).re =
      -(fanoLogCuspDensity u * u / (u ^ 2 + r ^ 2)) := by
    simp only [kernel, Complex.div_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_sub, mul_one, add_zero,
      sub_zero, mul_neg, neg_mul, neg_neg, neg_div, zero_div, pow_two]
  have hFlip : (∫ u in (-1 : ℝ)..0, (kernel u).re) =
      ∫ u in (0 : ℝ)..1, (kernel (-u)).re := by
    simpa using (intervalIntegral.integral_comp_neg (fun u => (kernel u).re)
      (a := (0 : ℝ)) (b := 1)).symm
  change Complex.reCLM (∫ u in (-1 : ℝ)..1, kernel u) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hC.intervalIntegrable (-1) 1)]
  change (∫ u in (-1 : ℝ)..1, (kernel u).re) = _
  have hCR : Continuous (fun u : ℝ => (kernel u).re) := Complex.continuous_re.comp hC
  have hCFlip : Continuous (fun u : ℝ => (kernel (-u)).re) := hCR.comp continuous_neg
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCR.intervalIntegrable (-1) 0) (hCR.intervalIntegrable 0 1), hFlip,
    ← intervalIntegral.integral_add (hCFlip.intervalIntegrable 0 1)
      (hCR.intervalIntegrable 0 1), ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hu
  have hLeft : fanoLogCuspDensity (-u) = 1 :=
    ite_eq_right (by linarith [hu.1])
  simp only [hRe, hLeft, neg_sq]
  ring

-- Use the real scalar derivative instances of Mathlib's logarithm lemmas.
attribute [-instance] RCLike.toInnerProductSpaceReal in
/-- Integrate the singular comparison function on a band with positive lower endpoint. -/
private lemma fano_cusp_log_integral (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ u in r..1, (1 - Real.log u)⁻¹ / u) = Real.log (1 - Real.log r) := by
  have hOn : ∀ u ∈ Icc r (1 : ℝ), 0 < 1 - Real.log u :=
    fun u hu => one_sub_log_pos (hr.trans_le hu.1) hu.2
  have hLog : ContinuousOn (fun u : ℝ => Real.log u) (Icc r 1) :=
    fun u hu => (Real.continuousAt_log (hr.trans_le hu.1).ne').continuousWithinAt
  have hInner : ContinuousOn (fun u : ℝ => 1 - Real.log u) (Icc r 1) :=
    continuousOn_const.sub hLog
  have hPrimitive : ContinuousOn (fun u : ℝ => -Real.log (1 - Real.log u)) (Icc r 1) :=
    (hInner.log (fun u hu => (hOn u hu).ne')).neg
  have hF : ContinuousOn (fun u : ℝ => (1 - Real.log u)⁻¹ / u) (Icc r 1) :=
    (hInner.inv₀ (fun u hu => (hOn u hu).ne')).div continuousOn_id
      (fun u hu => (hr.trans_le hu.1).ne')
  have hDerivative (u : ℝ) (hu : u ∈ Ioo r 1) :
      HasDerivAt (fun v : ℝ => -Real.log (1 - Real.log v)) ((1 - Real.log u)⁻¹ / u) u := by
    have hU := hr.trans hu.1
    have hD : HasDerivAt (fun v : ℝ => 1 - Real.log v) (-u⁻¹) u :=
      (Real.hasDerivAt_log hU.ne').const_sub 1
    rw [show (1 - Real.log u)⁻¹ / u = -(-u⁻¹ / (1 - Real.log u)) by ring]
    exact (hD.log (one_sub_log_pos hU hu.2.le).ne').neg
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr1 hPrimitive
    hDerivative (hF.intervalIntegrable_of_Icc hr1)

private lemma fano_cusp_real_bound (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∫ u in (-1 : ℝ)..1, (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u)).re ≤
      -(Real.log (1 - Real.log r) / 2) := by
  let integrand (u : ℝ) := (fanoLogCuspDensity u - 1) * u / (u ^ 2 + r ^ 2)
  let halfSecant (u : ℝ) := ((1 - Real.log u)⁻¹ / u) / 2
  have hIntC : Continuous integrand :=
    ((fano_cusp_continuous.sub continuous_const).mul continuous_id).div
      (by fun_prop) (fun u => by positivity)
  have hIntNonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ integrand u := by
    unfold integrand
    have hDiff : 0 ≤ fanoLogCuspDensity u - 1 := by
      by_cases h : 0 < u
      · rw [fanoLogCuspDensity, ite_eq_left h, add_sub_cancel_left]
        exact (inv_pos.mpr (one_sub_log_pos (lt_min h zero_lt_one) (min_le_right u 1))).le
      · simp [fanoLogCuspDensity, h]
    exact div_nonneg (mul_nonneg hDiff hu) (by positivity)
  have hNear : 0 ≤ ∫ u in (0 : ℝ)..r, integrand u :=
    intervalIntegral.integral_nonneg hr.le (fun u hu => hIntNonneg u hu.1)
  have hHalfC : ContinuousOn halfSecant (Icc r 1) := by
    intro u hu
    have hu0 := hr.trans_le hu.1
    have hInner : ContinuousAt (fun v : ℝ => 1 - Real.log v) u :=
      continuousAt_const.sub (Real.continuousAt_log hu0.ne')
    have hQ := (hInner.inv₀ (one_sub_log_pos hu0 hu.2).ne').div continuousAt_id hu0.ne'
    exact (hQ.div_const 2).continuousWithinAt
  have hFar : (∫ u in r..1, halfSecant u) ≤ ∫ u in r..1, integrand u := by
    apply intervalIntegral.integral_mono_on hr1 (hHalfC.intervalIntegrable_of_Icc hr1)
      (hIntC.intervalIntegrable r 1)
    intro u hu
    have hu0 := hr.trans_le hu.1
    have hInv : 0 ≤ (1 - Real.log u)⁻¹ := (inv_pos.mpr (one_sub_log_pos hu0 hu.2)).le
    have hSq : r ^ 2 ≤ u ^ 2 := by
      have h := mul_nonneg (sub_nonneg.mpr hu.1) (add_nonneg hu0.le hr.le)
      nlinarith
    dsimp only [halfSecant, integrand]
    rw [show fanoLogCuspDensity u - 1 = (1 - Real.log u)⁻¹ by
      simp [fanoLogCuspDensity, hu0, min_eq_left hu.2]]
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      (1 - Real.log u)⁻¹ * (u ^ 2 + r ^ 2) ≤
          (1 - Real.log u)⁻¹ * (u ^ 2 + u ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hSq _) hInv
      _ = (1 - Real.log u)⁻¹ * u * (u * 2) := by ring
  have hFarValue : (∫ u in r..1, halfSecant u) = Real.log (1 - Real.log r) / 2 := by
    change (∫ u in r..1, ((1 - Real.log u)⁻¹ / u) / 2) = _
    rw [intervalIntegral.integral_div, fano_cusp_log_integral r hr hr1]
  rw [hFarValue] at hFar
  rw [fano_cusp_fold r hr]
  change -(∫ u in (0 : ℝ)..1, integrand u) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hIntC.intervalIntegrable 0 r) (hIntC.intervalIntegrable r 1)]
  linarith

/-- A continuous positive spectral density can lack a finite Cauchy boundary
value at an interior point of a compact band. -/
theorem fano_continuous_density_no_boundary :
    Continuous fanoLogCuspDensity ∧ (∀ u : ℝ, 0 < fanoLogCuspDensity u) ∧
      ¬ ∃ L : ℂ, Tendsto
        (fun r : ℝ => ∫ u in (-1 : ℝ)..1, (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u))
        (𝓝[>] 0) (𝓝 L) := by
  refine ⟨fano_cusp_continuous, fano_cusp_pos, ?_⟩
  rintro ⟨L, hL⟩
  have hLog := Real.tendsto_log_atTop.comp cusp_inner_tendsto
  have hBoundLimit : Tendsto (fun r : ℝ => -(Real.log (1 - Real.log r) / 2))
      (𝓝[>] 0) atBot := by
    rw [tendsto_neg_atBot_iff]
    exact hLog.atTop_div_const (by norm_num)
  have hDiverges : Tendsto
      (fun r : ℝ => (∫ u in (-1 : ℝ)..1, (fanoLogCuspDensity u : ℂ) / ((r : ℂ) * I - u)).re)
      (𝓝[>] 0) atBot := by
    refine tendsto_atBot.2 (fun B => ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      tendsto_atBot.1 hBoundLimit B] with r hr hr1 hB
    exact (fano_cusp_real_bound r hr (mem_Iio.mp hr1).le).trans hB
  exact not_tendsto_nhds_of_tendsto_atBot hDiverges L.re
    ((Complex.continuous_re.tendsto L).comp hL)

end Coelestis.AMOPhysics
