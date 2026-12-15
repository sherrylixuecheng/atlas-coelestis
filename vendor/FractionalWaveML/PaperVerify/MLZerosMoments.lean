import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # ML zeros paper, (eq:moments)

For `p > 0`: `∫₀¹ r^{p-1}(-log r) dr = 1/p²`, and
`∫₀^∞ e^{-r} r^{p-1} |log r| dr ≤ Γ(p)ψ(p) + 2/p²` (`ψ` the digamma function). -/

open Real MeasureTheory Set Filter Topology

namespace PaperVerify.MLZeros

variable {p : ℝ}

/-- Antiderivative `g(r) = r^p/p² - r^p log r / p`. -/
noncomputable def gAnti (p r : ℝ) : ℝ := r ^ p / p ^ 2 - r ^ p * Real.log r / p

lemma hasDerivAt_gAnti (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (gAnti p) (-(r ^ (p - 1) * Real.log r)) r := by
  have h1 := Real.hasDerivAt_rpow_const (x := r) (p := p) (Or.inl hr.ne')
  have h2 := h1.mul (Real.hasDerivAt_log hr.ne')
  have H : HasDerivAt (gAnti p) _ r := (h1.div_const (p ^ 2)).sub (h2.div_const p)
  convert H using 1
  have hrp : r ^ p = r ^ (p - 1) * r := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  rw [hrp]; field_simp; ring

lemma continuousOn_gAnti (hp : 0 < p) : ContinuousOn (gAnti p) (Icc 0 1) := by
  intro r hr
  rcases (mem_Icc.1 hr).1.eq_or_lt with h0 | h0
  · subst h0
    -- continuity from the right at 0
    have hval : gAnti p 0 = 0 := by
      simp [gAnti, Real.zero_rpow hp.ne']
    apply ContinuousWithinAt.mono _ (Icc_subset_Ici_self)
    rw [ContinuousWithinAt, hval]
    have hA : Tendsto (fun r : ℝ => r ^ p / p ^ 2) (𝓝[≥] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.div_const (p ^ 2))
      rw [Real.zero_rpow hp.ne', zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hB : Tendsto (fun r : ℝ => r ^ p * Real.log r / p) (𝓝[≥] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => Real.log r * r ^ p) (𝓝[>] 0) (𝓝 0) :=
        tendsto_log_mul_rpow_nhdsGT_zero hp
      have h2 : Tendsto (fun r : ℝ => r ^ p * Real.log r / p) (𝓝[>] 0) (𝓝 0) := by
        have := h1.div_const p
        rw [zero_div] at this
        refine this.congr fun r => ?_
        ring
      -- at r = 0 the value is 0
      have h3 : Tendsto (fun r : ℝ => r ^ p * Real.log r / p) (pure 0) (𝓝 0) := by
        have := tendsto_pure_nhds (fun r : ℝ => r ^ p * Real.log r / p) 0
        simpa using this
      have := h3.sup h2
      rwa [← nhdsWithin_singleton, ← nhdsWithin_union, singleton_union, Ioi_insert] at this
    have := hA.sub hB
    rw [sub_zero] at this
    exact this
  · exact (hasDerivAt_gAnti hp h0).continuousAt.continuousWithinAt

/-- `∫₀¹ r^{p-1}(-log r) dr = 1/p²`. -/
theorem integral_rpow_neg_log (hp : 0 < p) :
    ∫ r in (0:ℝ)..1, -(r ^ (p - 1) * Real.log r) = 1 / p ^ 2 := by
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (gAnti p) (-(x ^ (p - 1) * Real.log x)) x :=
    fun x hx => hasDerivAt_gAnti hp hx.1
  have hnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ -(x ^ (p - 1) * Real.log x) := by
    intro x hx
    have := Real.log_neg hx.1 hx.2
    have := Real.rpow_pos_of_pos hx.1 (p - 1)
    nlinarith
  have hint : IntervalIntegrable (fun x => -(x ^ (p - 1) * Real.log x)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_gAnti hp) hderiv hnn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (continuousOn_gAnti hp)
    hderiv hint]
  simp [gAnti, Real.zero_rpow hp.ne']

lemma abs_log_le (hp : 0 < p) {r : ℝ} (hr : 0 < r) : |Real.log r| ≤ r + 2 / p * r ^ (-(p / 2)) := by
  have hq : 0 < p / 2 := by positivity
  rcases le_or_gt 1 r with h1 | h1
  · have hl : 0 ≤ Real.log r := Real.log_nonneg h1
    have := Real.log_le_sub_one_of_pos hr
    have : 0 ≤ 2 / p * r ^ (-(p / 2)) := by positivity
    rw [abs_of_nonneg hl]; linarith
  · have hl : Real.log r < 0 := Real.log_neg hr h1
    rw [abs_of_neg hl]
    have he : r ^ (-(p / 2)) = Real.exp (-(p / 2) * Real.log r) := by
      rw [Real.rpow_def_of_pos hr]; ring_nf
    have := Real.add_one_le_exp (-(p / 2) * Real.log r)
    have h2 : p / 2 * -Real.log r ≤ r ^ (-(p / 2)) := by rw [he]; nlinarith
    have h3 : -Real.log r ≤ 2 / p * r ^ (-(p / 2)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
    linarith

lemma integrableOn_exp_rpow_log (hp : 0 < p) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (p - 1) * Real.log r) (Ioi 0) := by
  have hI1 := Real.GammaIntegral_convergent (by linarith : (0:ℝ) < p + 1)
  have hI2 := Real.GammaIntegral_convergent (by linarith : (0:ℝ) < p / 2)
  have hm : AEStronglyMeasurable (fun r : ℝ => Real.exp (-r) * r ^ (p - 1) * Real.log r)
      (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable; fun_prop
  refine (hI1.add (hI2.const_mul (2 / p))).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have hl := abs_log_le hp hr0
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
  have e1 : r ^ (p - 1) * r = r ^ (p + 1 - 1) := by
    rw [← Real.rpow_add_one hr0.ne']; ring_nf
  have e2 : r ^ (p - 1) * r ^ (-(p / 2)) = r ^ (p / 2 - 1) := by
    rw [← Real.rpow_add hr0]; ring_nf
  calc Real.exp (-r) * r ^ (p - 1) * |Real.log r|
      ≤ Real.exp (-r) * r ^ (p - 1) * (r + 2 / p * r ^ (-(p / 2))) := by gcongr
    _ = Real.exp (-r) * (r ^ (p - 1) * r) + 2 / p * (Real.exp (-r) * (r ^ (p - 1) * r ^ (-(p / 2)))) := by
        ring
    _ = _ := by rw [e1, e2]; rfl

/-- **(eq:moments), second inequality.** -/
theorem moments_log (hp : 0 < p) :
    ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| ≤
      (∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * Real.log r) + 2 / p ^ 2 := by
  set K : ℝ → ℝ := fun r => Real.exp (-r) * r ^ (p - 1) * -Real.log r
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (gAnti p) (-(x ^ (p - 1) * Real.log x)) x :=
    fun x hx => hasDerivAt_gAnti hp hx.1
  have hnn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ -(x ^ (p - 1) * Real.log x) := by
    intro x hx
    have := Real.log_neg hx.1 hx.2
    have := Real.rpow_pos_of_pos hx.1 (p - 1)
    nlinarith
  have hint01 : IntegrableOn (fun x => -(x ^ (p - 1) * Real.log x)) (Ioc 0 1) :=
    intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_gAnti hp) hderiv hnn
  have hK : IntegrableOn K (Ioc 0 1) := by
    refine hint01.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
    have hrp := Real.rpow_pos_of_pos hr.1 (p - 1)
    have he : Real.exp (-r) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [hr.1]
    simp only [K, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hrp.le) (by linarith))]
    calc Real.exp (-r) * r ^ (p - 1) * -Real.log r ≤ 1 * r ^ (p - 1) * -Real.log r := by
          gcongr; nlinarith
      _ = -(r ^ (p - 1) * Real.log r) := by ring
  have hKle : ∫ r in Ioc (0:ℝ) 1, K r ≤ 1 / p ^ 2 := by
    rw [← integral_rpow_neg_log hp, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_mono_on hK hint01 measurableSet_Ioc fun r hr => ?_
    have hl : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2
    have hrp := Real.rpow_pos_of_pos hr.1 (p - 1)
    have he : Real.exp (-r) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [hr.1]
    simp only [K]
    calc Real.exp (-r) * r ^ (p - 1) * -Real.log r ≤ 1 * r ^ (p - 1) * -Real.log r := by
          gcongr; nlinarith
      _ = -(r ^ (p - 1) * Real.log r) := by ring
  have hJ := integrableOn_exp_rpow_log hp
  have hKi : IntegrableOn ((Ioc (0:ℝ) 1).indicator K) (Ioi 0) :=
    (hK.integrable_indicator measurableSet_Ioc).integrableOn
  have hpt : ∀ r ∈ Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| =
      Real.exp (-r) * r ^ (p - 1) * Real.log r + 2 * (Ioc (0:ℝ) 1).indicator K r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h1 : r ≤ 1
    · rw [indicator_of_mem (show r ∈ Ioc (0:ℝ) 1 from ⟨hr0, h1⟩), abs_of_nonpos (Real.log_nonpos hr0.le h1)]
      simp only [K]; ring
    · rw [indicator_of_notMem (show r ∉ Ioc (0:ℝ) 1 from fun h => h1 h.2),
        abs_of_nonneg (Real.log_nonneg (le_of_lt (not_le.1 h1)))]
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add hJ (hKi.const_mul 2),
    integral_const_mul, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.2 Ioc_subset_Ioi_self]
  have := mul_le_mul_of_nonneg_left hKle (by norm_num : (0:ℝ) ≤ 2)
  have e : 2 * (1 / p ^ 2) = 2 / p ^ 2 := by ring
  linarith

/-- `Γ(p)ψ(p) = ∫₀^∞ e^{-r} r^{p-1} log r dr`. -/
lemma Gamma_mul_digamma_eq (hp : 0 < p) :
    (Complex.Gamma p * Complex.digamma p).re =
      ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * Real.log r := by
  have hre : 0 < (p : ℂ).re := by simpa using hp
  have hG : Complex.Gamma p ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  rw [Complex.digamma_def, logDeriv_apply, mul_div_cancel₀ _ hG,
    (Complex.hasDerivAt_Gamma_of_re_pos hre).deriv]
  have : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((p : ℂ) - 1) * ((Real.log t : ℂ) * (Real.exp (-t) : ℂ)) =
      ((∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * Real.log r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht
    rw [show ((p : ℂ) - 1) = ((p - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow ht0]
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- **(eq:moments)** in the paper's form: `∫₀^∞ e^{-r} r^{p-1}|log r| ≤ Γ(p)ψ(p) + 2/p²`. -/
theorem moments_log_digamma (hp : 0 < p) :
    ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| ≤
      (Complex.Gamma p * Complex.digamma p).re + 2 / p ^ 2 := by
  rw [Gamma_mul_digamma_eq hp]; exact moments_log hp

end PaperVerify.MLZeros
