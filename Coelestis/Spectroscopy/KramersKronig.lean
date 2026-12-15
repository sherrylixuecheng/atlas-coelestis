import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# SP-16 · Kramers–Kronig relations for a single relaxation pole

For the susceptibility `χ(ω) = 1 / (a - iω)` with a positive decay rate `a`, both
dispersion relations follow from the complex principal value `PV ∫ χ(x)/(x-ω) dx = iπχ(ω)`.
This convention corresponds to the Fourier kernel `exp(+iωt)`. Both the outer cutoff and
the removed neighbourhood are symmetric about the observation frequency, and their limits
are independent. The proof pairs opposite sides of the singularity, then uses arctangent
and logarithmic primitives. General analytic susceptibilities are outside this statement.
-/

namespace Coelestis.Spectroscopy

open Complex Filter Topology MeasureTheory Set

/-- Frequency response with one relaxation pole in the lower complex half-plane. -/
noncomputable def relaxationPole (a ω : ℝ) : ℂ :=
  ((a : ℂ) - (ω : ℂ) * I)⁻¹

/-- The symmetrically truncated Cauchy integral at `ω`, with outer radius `R` and hole
radius `ε`. Pairing the two sides gives the indicated integral over offsets. -/
noncomputable def dispersionCutoff (χ : ℝ → ℂ) (ω R ε : ℝ) : ℂ :=
  ∫ t in ε..R, (χ (ω + t) - χ (ω - t)) / (t : ℂ)

private theorem poleDen_ne_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (a : ℂ) - (x : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [ha.ne'] at this

private theorem continuous_relaxationPole {a : ℝ} (ha : 0 < a) :
    Continuous (relaxationPole a) := by
  unfold relaxationPole
  exact (by fun_prop : Continuous fun x : ℝ => (a : ℂ) - (x : ℂ) * I).inv₀
    (poleDen_ne_zero ha)

private theorem relaxationPole_re (a x : ℝ) :
    (relaxationPole a x).re = a / (a ^ 2 + x ^ 2) := by
  simp [relaxationPole, inv_re, normSq_apply, pow_two]

private theorem relaxationPole_im (a x : ℝ) :
    (relaxationPole a x).im = x / (a ^ 2 + x ^ 2) := by
  simp [relaxationPole, inv_im, normSq_apply, pow_two]

private theorem centered_integral_re {a : ℝ} (ha : 0 < a) (ω R : ℝ) :
    (∫ x in ω - R..ω + R, relaxationPole a x).re =
      Real.arctan ((ω + R) / a) - Real.arctan ((ω - R) / a) := by
  have h := Complex.reCLM.intervalIntegral_comp_comm
    ((continuous_relaxationPole ha).intervalIntegrable (μ := volume) (ω - R) (ω + R))
  simp only [Complex.reCLM_apply, relaxationPole_re] at h
  rw [← h, integral_div_sq_add_sq]

private theorem centered_integral_im {a : ℝ} (ha : 0 < a) (ω R : ℝ) :
    (∫ x in ω - R..ω + R, relaxationPole a x).im =
      (Real.log (a ^ 2 + (ω + R) ^ 2) - Real.log (a ^ 2 + (ω - R) ^ 2)) / 2 := by
  have h := Complex.imCLM.intervalIntegral_comp_comm
    ((continuous_relaxationPole ha).intervalIntegrable (μ := volume) (ω - R) (ω + R))
  simp only [Complex.imCLM_apply, relaxationPole_im] at h
  rw [← h, integral_id_div_sq_add_sq ha.ne']

private theorem centered_integral_atTop {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun R => ∫ x in ω - R..ω + R, relaxationPole a x) atTop
      (𝓝 (Real.pi : ℂ)) := by
  let f : ℝ → ℂ := fun R => ∫ x in ω - R..ω + R, relaxationPole a x
  have hright : Tendsto (fun R : ℝ => (ω + R) / a) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b * a - ω)] with R hR
    exact (le_div_iff₀ ha).2 (by linarith)
  have hleft : Tendsto (fun R : ℝ => (ω - R) / a) atTop atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (ω - b * a)] with R hR
    exact (div_le_iff₀ ha).2 (by linarith)
  have hr : Tendsto (fun R => (f R).re) atTop (𝓝 Real.pi) := by
    have hπ : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
    simpa [f, centered_integral_re ha, Function.comp_def, hπ] using
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hright).sub
        ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hleft)
  have hdiv (c : ℝ) : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c
  have hp : Tendsto (fun R : ℝ => (a / R) ^ 2 + (ω / R + 1) ^ 2) atTop (𝓝 1) := by
    simpa using ((hdiv a).pow 2).add (((hdiv ω).add_const 1).pow 2)
  have hm : Tendsto (fun R : ℝ => (a / R) ^ 2 + (ω / R - 1) ^ 2) atTop (𝓝 1) := by
    simpa using ((hdiv a).pow 2).add (((hdiv ω).sub_const 1).pow 2)
  have hratio : Tendsto (fun R : ℝ => (a ^ 2 + (ω + R) ^ 2) / (a ^ 2 + (ω - R) ^ 2))
      atTop (𝓝 1) := by
    have h := hp.div hm one_ne_zero
    rw [div_self one_ne_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hden : a ^ 2 + (ω - R) ^ 2 ≠ 0 := by positivity
    have hden' : (a / R) ^ 2 + (ω / R - 1) ^ 2 ≠ 0 := by positivity
    change ((a / R) ^ 2 + (ω / R + 1) ^ 2) / ((a / R) ^ 2 + (ω / R - 1) ^ 2) =
      (a ^ 2 + (ω + R) ^ 2) / (a ^ 2 + (ω - R) ^ 2)
    field_simp [hR.ne', hden, hden']
  have hi : Tendsto (fun R => (f R).im) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    simp only [Real.log_one] at h
    have h' := h.div_const 2
    rw [zero_div] at h'
    refine h'.congr fun R => ?_
    simp only [Function.comp_apply, f, centered_integral_im ha]
    rw [Real.log_div (by positivity) (by positivity)]
  have hpair := hr.prodMk_nhds hi
  simpa [f, Function.comp_def, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using
    ((Complex.equivRealProdCLM.symm.continuous.tendsto
    (Real.pi, 0)).comp hpair)

private theorem centered_integral_atZero {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun ε => ∫ x in ω - ε..ω + ε, relaxationPole a x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (continuous_relaxationPole ha).intervalIntegrable (μ := volume)
  have hp := intervalIntegral.continuous_primitive h ω
  have he (ε : ℝ) :
      (∫ x in ω - ε..ω + ε, relaxationPole a x) =
        (∫ x in ω..ω + ε, relaxationPole a x) -
          (∫ x in ω..ω - ε, relaxationPole a x) := by
    have := intervalIntegral.integral_add_adjacent_intervals (h ω (ω - ε))
      (h (ω - ε) (ω + ε))
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using this)
  have hc : Continuous (fun ε : ℝ => ∫ x in ω - ε..ω + ε, relaxationPole a x) := by
    simp_rw [he]
    exact (hp.comp (continuous_const.add continuous_id)).sub
      (hp.comp (continuous_const.sub continuous_id))
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem paired_pole {a : ℝ} (ha : 0 < a) (ω : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (relaxationPole a (ω + t) - relaxationPole a (ω - t)) / (t : ℂ) =
      (I * relaxationPole a ω) *
        (relaxationPole a (ω + t) + relaxationPole a (ω - t)) := by
  unfold relaxationPole
  have h₀ := poleDen_ne_zero ha ω
  have hPlus := poleDen_ne_zero ha (ω + t)
  have hMinus := poleDen_ne_zero ha (ω - t)
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  have hsum : ((a : ℂ) - (↑(ω + t) : ℂ) * I) + (↑a - (↑(ω - t) : ℂ) * I) =
      2 * (↑a - (ω : ℂ) * I) := by push_cast; ring
  have hdiff : ((a : ℂ) - (↑(ω - t) : ℂ) * I) - (↑a - (↑(ω + t) : ℂ) * I) =
      2 * I * (t : ℂ) := by push_cast; ring
  rw [inv_add_inv hPlus hMinus, inv_sub_inv hPlus hMinus, hsum, hdiff]
  generalize (a : ℂ) - (ω : ℂ) * I = z at h₀ ⊢
  generalize hdEq : ((a : ℂ) - (↑(ω + t) : ℂ) * I) * (↑a - (↑(ω - t) : ℂ) * I) = d
  have hd : d ≠ 0 := by subst d; exact mul_ne_zero hPlus hMinus
  field_simp [h₀, hd, ht']

private theorem dispersionCutoff_eq {a : ℝ} (ha : 0 < a) (ω R ε : ℝ)
    (hε : 0 < ε) (hR : ε ≤ R) :
    dispersionCutoff (relaxationPole a) ω R ε =
      (I * relaxationPole a ω) *
        ((∫ x in ω - R..ω + R, relaxationPole a x) -
         (∫ x in ω - ε..ω + ε, relaxationPole a x)) := by
  have hc := continuous_relaxationPole ha
  unfold dispersionCutoff
  calc
    _ = ∫ t in ε..R, (I * relaxationPole a ω) *
        (relaxationPole a (ω + t) + relaxationPole a (ω - t)) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hR
      intro t ht
      exact paired_pole ha ω (hε.trans ht.1).ne'
    _ = _ := by
      have hPlus : IntervalIntegrable (fun t => relaxationPole a (ω + t)) volume ε R :=
        (hc.comp (continuous_const.add continuous_id)).intervalIntegrable ε R
      have hMinus : IntervalIntegrable (fun t => relaxationPole a (ω - t)) volume ε R :=
        (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable ε R
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hPlus hMinus,
        intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left]
      congr 1
      have h₁ := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (ω - R) (ω - ε))
        (hc.intervalIntegrable (ω - ε) (ω + ε))
      have h₂ := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) (ω - R) (ω + ε))
        (hc.intervalIntegrable (ω + ε) (ω + R))
      rw [← h₂, ← h₁]
      abel

/-- The complex Kramers–Kronig relation for one relaxation pole. The limit in the
product filter allows the outer radius to grow and the inner radius to shrink independently. -/
theorem relaxationPole_kramersKronig {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun (p : ℝ × ℝ) => dispersionCutoff (relaxationPole a) ω p.1 p.2)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (I * (Real.pi : ℂ) * relaxationPole a ω)) := by
  have hOuter := (centered_integral_atTop ha ω).comp
    (tendsto_fst (f := atTop) (g := 𝓝[>] (0 : ℝ)))
  have hInner := (centered_integral_atZero ha ω).comp
    (tendsto_snd (f := (atTop : Filter ℝ)) (g := 𝓝[>] (0 : ℝ)))
  have h := (hOuter.sub hInner).const_mul (I * relaxationPole a ω)
  simp only [sub_zero] at h
  rw [mul_right_comm] at h
  refine h.congr' ?_
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).prod_mk (hpositive.and hsmall)] with p hp
  exact (dispersionCutoff_eq ha ω p.1 p.2 hp.2.1 (hp.2.2.le.trans hp.1)).symm

/-- The two real Kramers–Kronig relations, in unnormalized form. The cutoff integral
of the absorptive part tends to `π Re χ`, and that of the dispersive part to `−π Im χ`. -/
theorem relaxationPole_kramersKronig_components {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole a) ω p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * (relaxationPole a ω).re)) ∧
      Tendsto (fun (p : ℝ × ℝ) => (dispersionCutoff (relaxationPole a) ω p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi * (relaxationPole a ω).im)) := by
  let h := relaxationPole_kramersKronig ha ω
  exact ⟨by simpa [Function.comp_def, mul_im, mul_re] using (continuous_im.tendsto _).comp h,
    by simpa [Function.comp_def, mul_im, mul_re] using (continuous_re.tendsto _).comp h⟩

end Coelestis.Spectroscopy
