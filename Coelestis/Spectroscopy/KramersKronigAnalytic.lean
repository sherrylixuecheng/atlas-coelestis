import Coelestis.Spectroscopy.KramersKronig
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# SP-08 · Kramers–Kronig relations for a decaying analytic response

The response is holomorphic in the open upper half-plane, continuous on the closed
upper half-plane and complex differentiable at the observation frequency. It decays
uniformly at infinity in the closed upper half-plane. The Fourier convention is
`exp(+iωt)`; the outer and inner symmetric cutoffs have independent limits.

Subtract a lower-half-plane pole matching the boundary value at the observation
frequency. The resulting Cauchy quotient extends continuously at that frequency.
The Cauchy–Goursat theorem on expanding rectangles makes its real-axis integral
tend to zero. The remaining pole contributes the known principal value (SP-16).
-/

namespace Coelestis.Spectroscopy

open Complex Filter Topology MeasureTheory Set

private theorem expanding_rectangle {f : ℂ → ℂ}
    (hCont : ContinuousOn f {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ f {z | 0 < z.im})
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ →
      ‖z‖ * ‖f z‖ ≤ δ) :
    Tendsto (fun R : ℝ => ∫ x in -R..R, f x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨B, hB⟩ := hDecay (δ / 8) (by positivity)
  filter_upwards [eventually_ge_atTop (max 1 B)] with R hR
  have hRpos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hBR : B ≤ R := (le_max_right _ _).trans hR
  have hbound (z : ℂ) (hz : 0 ≤ z.im) (hn : R ≤ ‖z‖) :
      ‖f z‖ ≤ δ / 8 / R := by
    apply (le_div_iff₀ hRpos).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans (hB z hz (hBR.trans hn))
  have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f (- (R : ℂ)) ((R : ℂ) + (R : ℂ) * I)
    (hCont.mono (by
      intro z hz
      simp only [mem_reProdIm, neg_re, ofReal_re, neg_im, ofReal_im, neg_zero,
        add_re, mul_re, I_re, I_im, mul_zero, sub_zero, add_zero,
        add_im, mul_im, mul_one, zero_add, uIcc_of_le hRpos.le] at hz
      exact hz.2.1))
    (hDiff.mono (by
      intro z hz
      simp only [mem_reProdIm, neg_im, ofReal_im, neg_zero, add_im, mul_im, ofReal_re, I_im,
        mul_one, zero_mul, zero_add, add_zero, min_eq_left hRpos.le] at hz
      exact hz.2.1))
  simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, add_re, mul_re, I_re, I_im,
    mul_zero, sub_zero, add_zero, add_im, mul_im, mul_one, zero_add,
    ofReal_zero, zero_mul, ofReal_neg, smul_eq_mul] at hrect
  have hTop : ‖∫ x : ℝ in -R..R, f (x + (R : ℂ) * I)‖ ≤ 2 * (δ / 8) := by
    calc
      _ ≤ (δ / 8 / R) * |R - -R| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun x _ => hbound ((x : ℂ) + (R : ℂ) * I) (by simpa using hRpos.le) (by
          simpa using (Complex.im_le_norm (x + (R : ℂ) * I))))
      _ = _ := by rw [abs_of_nonneg (by linarith)]; field_simp; ring
  have hSide (a : ℝ) (ha : |a| = R) :
      ‖∫ y : ℝ in 0..R, f ((a : ℂ) + (y : ℂ) * I)‖ ≤ δ / 8 := by
    calc
      _ ≤ (δ / 8 / R) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y hy => hbound ((a : ℂ) + (y : ℂ) * I) (by
          rw [uIoc_of_le hRpos.le] at hy
          simpa using hy.1.le) (by
          simpa [ha] using (Complex.abs_re_le_norm ((a : ℂ) + (y : ℂ) * I))))
      _ = _ := by rw [sub_zero, abs_of_pos hRpos]; field_simp
  have hL := hSide (-R) (by simp [abs_of_pos hRpos])
  have hU := hSide R (abs_of_pos hRpos)
  rw [dist_zero_right]
  have he :
      (∫ x : ℝ in -R..R, f x) =
        (∫ x : ℝ in -R..R, f (x + (R : ℂ) * I)) -
        I * (∫ y : ℝ in 0..R, f (R + (y : ℂ) * I)) +
        I * (∫ y : ℝ in 0..R, f (- (R : ℂ) + (y : ℂ) * I)) := by
    linear_combination hrect
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  have hh := norm_sub_le (∫ x : ℝ in -R..R, f (x + (R : ℂ) * I))
    (I * (∫ y : ℝ in 0..R, f (R + (y : ℂ) * I)))
  simp only [norm_mul, norm_I, one_mul, ofReal_neg] at hh ⊢ hL
  linarith

private theorem centered_integral_atZero_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun ε => ∫ x in -ε..ε, f x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := hf.intervalIntegrable (μ := volume)
  have hp := intervalIntegral.continuous_primitive h 0
  have he (ε : ℝ) :
      (∫ x in -ε..ε, f x) = (∫ x in 0..ε, f x) - (∫ x in 0..-ε, f x) := by
    have := intervalIntegral.integral_add_adjacent_intervals (h 0 (-ε)) (h (-ε) ε)
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using this)
  have hc : Continuous (fun ε : ℝ => ∫ x in -ε..ε, f x) := by
    simp_rw [he]
    exact hp.sub (hp.comp continuous_neg)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem centered_kramersKronig (F : ℂ → ℂ)
    (hCont : ContinuousOn F {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ F {z | 0 < z.im})
    (hBoundary : DifferentiableAt ℂ F 0)
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖F z‖ ≤ δ) :
    Tendsto (fun p : ℝ × ℝ => dispersionCutoff (fun x => F x) 0 p.1 p.2)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi : ℂ) * F 0)) := by
  let P (z : ℂ) : ℂ := F 0 * (1 - z * I)⁻¹
  have hDen {z : ℂ} (hz : 0 ≤ z.im) : (1 : ℂ) - z * I ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hPDiff {z : ℂ} (hz : 0 ≤ z.im) : DifferentiableAt ℂ P z := by
    have h : DifferentiableAt ℂ (fun z : ℂ => 1 - z * I) z := by fun_prop
    exact (h.inv (hDen hz)).const_mul _
  let G (z : ℂ) := F z - P z
  let g := dslope G 0
  have hG0 : G 0 = 0 := by simp [G, P]
  have hg (z : ℂ) (hz : z ≠ 0) : g z = G z / z := by
    rw [show g z = dslope G 0 z from rfl, dslope_of_ne _ hz]
    simp [slope_fun_def_field, hG0, div_eq_mul_inv, mul_comm]
  have hgCont : ContinuousOn g {z | 0 ≤ z.im} := by
    intro z hz
    by_cases he : z = 0
    · subst z
      exact ((continuousAt_dslope_same.2 (hBoundary.sub (hPDiff (by simp)))).continuousWithinAt)
    · exact (continuousWithinAt_dslope_of_ne he).2
        ((hCont z hz).sub (hPDiff hz).continuousAt.continuousWithinAt)
  have hgDiff : DifferentiableOn ℂ g {z | 0 < z.im} :=
    differentiableOn_dslope_of_notMem (by simp) |>.2
      (hDiff.sub (fun _ hz => (hPDiff hz.le).differentiableWithinAt))
  have hgDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ →
      ‖z‖ * ‖g z‖ ≤ δ := by
    intro δ hδ
    obtain ⟨B, hB⟩ := hDecay (δ / 2) (by positivity)
    refine ⟨max B (2 + ‖F 0‖ / (δ / 2)), ?_⟩
    intro z hz hnorm
    have hBz := (le_max_left _ _).trans hnorm
    have hzLarge := (le_max_right _ _).trans hnorm
    have hratio : 0 ≤ ‖F 0‖ / (δ / 2) := by positivity
    have hzpos : 0 < ‖z‖ := by linarith
    have hzne := norm_pos_iff.mp hzpos
    have hDbound : ‖z‖ ≤ ‖(1 : ℂ) - z * I‖ + 1 := by
      have h := norm_sub_le (1 : ℂ) (1 - z * I)
      rw [sub_sub_cancel, norm_mul, norm_I, mul_one, norm_one, add_comm] at h
      exact h
    have hPbound : ‖P z‖ ≤ δ / 2 := by
      dsimp [P]
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      apply (div_le_iff₀ (norm_pos_iff.mpr (hDen hz))).2
      rw [mul_comm]
      apply (div_le_iff₀ (by positivity : 0 < δ / 2)).1
      linarith
    rw [hg z hzne, norm_div, mul_div_cancel₀ _ (ne_of_gt hzpos)]
    exact (norm_sub_le _ _).trans (by
      change ‖F z‖ + ‖P z‖ ≤ δ
      linarith [hB z hz hBz])
  have hgReal : Continuous (fun x : ℝ => g x) :=
    hgCont.comp_continuous continuous_ofReal (fun x => by simp)
  have hOuter := (expanding_rectangle hgCont hgDiff hgDecay).comp
    (tendsto_fst (f := atTop) (g := 𝓝[>] (0 : ℝ)))
  have hInner := (centered_integral_atZero_of_continuous hgReal).comp
    (tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have hPole := (relaxationPole_kramersKronig (a := 1) one_pos 0).const_mul (F 0)
  simp only [relaxationPole, ofReal_zero, zero_mul, sub_zero, ofReal_one, inv_one, mul_one,
    mul_comm (F 0) (I * (Real.pi : ℂ))] at hPole
  have hSum := (hOuter.sub hInner).add hPole
  simp only [sub_zero, zero_add] at hSum
  apply hSum.congr'
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (hpositive.and hsmall)] with p hp
  obtain ⟨R, ε⟩ := p
  have hεR : ε ≤ R := hp.2.2.le.trans hp.1
  have hplus := hgReal.intervalIntegrable (μ := volume) ε R
  have hminus : IntervalIntegrable (fun t : ℝ => g (-(t : ℂ))) volume ε R := by
    have hc : Continuous (fun t : ℝ => g ((-t : ℝ) : ℂ)) := hgReal.comp continuous_neg
    simpa only [ofReal_neg] using hc.intervalIntegrable (μ := volume) ε R
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hgReal.intervalIntegrable (μ := volume) (-R) (-ε))
    (hgReal.intervalIntegrable (μ := volume) (-ε) ε)
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hgReal.intervalIntegrable (μ := volume) (-R) ε) hplus
  have hpair :
      ((∫ x : ℝ in -R..R, g x) - ∫ x : ℝ in -ε..ε, g x) =
        ∫ t : ℝ in ε..R, g t + g (-(t : ℂ)) := by
    rw [intervalIntegral.integral_add hplus hminus]
    have hs := intervalIntegral.integral_comp_sub_left (fun x : ℝ => g x) (a := ε) (b := R) 0
    simp only [zero_sub, ofReal_neg] at hs
    rw [hs, ← hsplit₂, ← hsplit₁]
    abel
  change ((∫ x : ℝ in -R..R, g x) - ∫ x : ℝ in -ε..ε, g x) +
    F 0 * dispersionCutoff (relaxationPole 1) 0 R ε = _
  rw [hpair]
  unfold dispersionCutoff
  simp only [zero_add, zero_sub]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (hplus.add hminus) ?_]
  · apply intervalIntegral.integral_congr_Ioo_of_le hεR
    intro t ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hp.2.1.trans ht.1).ne'
    dsimp only
    rw [hg _ ht', hg _ (neg_ne_zero.mpr ht')]
    simp only [ofReal_neg, G, P, relaxationPole, ofReal_one]
    field_simp [ht']
    ring
  · have ht (t : ℝ) (h : t ∈ Set.uIcc ε R) : (t : ℂ) ≠ 0 := by
      rw [uIcc_of_le hεR] at h
      exact ofReal_ne_zero.mpr (hp.2.1.trans_le h.1).ne'
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.const_mul
    refine ContinuousOn.div ?_ continuous_ofReal.continuousOn ht
    apply ContinuousOn.sub
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro t _
      exact hDen (by simp)
    · apply ContinuousOn.inv₀ (by fun_prop)
      intro t _
      exact hDen (by simp)

/-- The complex boundary Cauchy principal value for a decaying upper-half-plane response. -/
theorem analytic_kramersKronig (χ : ℂ → ℂ) (ω : ℝ)
    (hCont : ContinuousOn χ {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ χ {z | 0 < z.im})
    (hBoundary : DifferentiableAt ℂ χ (ω : ℂ))
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖χ z‖ ≤ δ) :
    Tendsto (fun p : ℝ × ℝ => dispersionCutoff (fun x => χ x) ω p.1 p.2)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi : ℂ) * χ ω)) := by
  let F (z : ℂ) := χ ((ω : ℂ) + z)
  have hMap : MapsTo (fun z : ℂ => (ω : ℂ) + z) {z | 0 ≤ z.im} {z | 0 ≤ z.im} :=
    fun z hz => by simpa [Set.mem_ofPred_eq] using hz
  have hMap' : MapsTo (fun z : ℂ => (ω : ℂ) + z) {z | 0 < z.im} {z | 0 < z.im} :=
    fun z hz => by simpa [Set.mem_ofPred_eq] using hz
  have hContF : ContinuousOn F {z | 0 ≤ z.im} :=
    hCont.comp (by fun_prop : ContinuousOn (fun z : ℂ => (ω : ℂ) + z) _) hMap
  have hDiffF : DifferentiableOn ℂ F {z | 0 < z.im} :=
    hDiff.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => (ω : ℂ) + z) _) hMap'
  have hBoundaryF : DifferentiableAt ℂ F 0 := by
    have hs : DifferentiableAt ℂ (fun z : ℂ => (ω : ℂ) + z) 0 := by fun_prop
    exact (show DifferentiableAt ℂ χ ((ω : ℂ) + 0) by simpa using hBoundary).comp 0 hs
  have hDecayF : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖F z‖ ≤ δ := by
    intro δ hδ
    obtain ⟨B, hB⟩ := hDecay δ hδ
    refine ⟨B + ‖(ω : ℂ)‖, fun z hz hn => hB _ (by simpa using hz) ?_⟩
    have ht := norm_sub_le ((ω : ℂ) + z) (ω : ℂ)
    rw [add_sub_cancel_left] at ht
    linarith
  simpa [F, dispersionCutoff, sub_eq_add_neg] using
    centered_kramersKronig F hContF hDiffF hBoundaryF hDecayF

/-- The two real dispersion relations for the absorptive and dispersive components. -/
theorem analytic_kramersKronig_components (χ : ℂ → ℂ) (ω : ℝ)
    (hCont : ContinuousOn χ {z | 0 ≤ z.im})
    (hDiff : DifferentiableOn ℂ χ {z | 0 < z.im})
    (hBoundary : DifferentiableAt ℂ χ (ω : ℂ))
    (hDecay : ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖χ z‖ ≤ δ) :
    Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (fun x => χ x) ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (χ ω).re)) ∧
      Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (fun x => χ x) ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (χ ω).im)) := by
  have h := analytic_kramersKronig χ ω hCont hDiff hBoundary hDecay
  exact ⟨by simpa [Function.comp_def, mul_im, mul_re] using (continuous_im.tendsto _).comp h,
    by simpa [Function.comp_def, mul_im, mul_re] using (continuous_re.tendsto _).comp h⟩

end Coelestis.Spectroscopy
