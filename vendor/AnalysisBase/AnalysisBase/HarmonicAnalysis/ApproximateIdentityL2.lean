import AnalysisBase.HarmonicAnalysis.ConvolutionLp

/-!
# Quantitative `L²` approximate identities

This file provides the measure-generic Minkowski inequality needed for Euclidean approximate
identities.  The kernel-facing theorem is deliberately abstract: a downstream project supplies
its own unit-mass kernel and first-moment bound.
-/

open MeasureTheory
open scoped ENNReal

namespace FunctionSpaces

/-- Minkowski's integral inequality for an a.e.-measurable `ℝ≥0∞`-valued integrand over
arbitrary sigma-finite / s-finite measures. -/
private theorem lintegral_rpow_lintegral_le_aemeasurable
    {alpha beta : Type*} [MeasurableSpace alpha] [MeasurableSpace beta]
    {mu : Measure alpha} [SigmaFinite mu] {nu : Measure beta} [SFinite nu]
    {p : ℝ} (hp : 1 ≤ p)
    {G : alpha → beta → ℝ≥0∞} (hG : AEMeasurable (Function.uncurry G) (mu.prod nu)) :
    (∫⁻ t, (∫⁻ s, G t s ∂nu) ^ p ∂mu) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (G t s) ^ p ∂mu) ^ (1 / p) ∂nu := by
  set g := AEMeasurable.mk (Function.uncurry G) hG with hgdef
  have hg_meas : Measurable g := hG.measurable_mk
  have hgae : Function.uncurry G =ᵐ[mu.prod nu] g := hG.ae_eq_mk
  have hmain : (∫⁻ t, (∫⁻ s, g (t, s) ∂nu) ^ p ∂mu) ^ (1 / p)
      ≤ ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂mu) ^ (1 / p) ∂nu :=
    Volterra.lintegral_rpow_lintegral_le
      (μ := mu) (ν := nu) hp (G := fun t s => g (t, s)) hg_meas
  have hLHS : (∫⁻ t, (∫⁻ s, G t s ∂nu) ^ p ∂mu)
      = ∫⁻ t, (∫⁻ s, g (t, s) ∂nu) ^ p ∂mu := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hgae] with t ht
    have hi : (∫⁻ s, G t s ∂nu) = ∫⁻ s, g (t, s) ∂nu := lintegral_congr_ae ht
    rw [hi]
  have hswap : ∀ᵐ z ∂(nu.prod mu), Function.uncurry G z.swap = g z.swap :=
    (Measure.measurePreserving_swap (μ := nu) (ν := mu)).quasiMeasurePreserving.ae hgae
  have hRHS : (∫⁻ s, (∫⁻ t, (G t s) ^ p ∂mu) ^ (1 / p) ∂nu)
      = ∫⁻ s, (∫⁻ t, (g (t, s)) ^ p ∂mu) ^ (1 / p) ∂nu := by
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with s hs
    have hi : (∫⁻ t, (G t s) ^ p ∂mu) = ∫⁻ t, (g (t, s)) ^ p ∂mu := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs] with t ht
      exact congrArg (· ^ p) ht
    rw [hi]
  rw [hLHS, hRHS]
  exact hmain

/-- Vector-valued continuous Minkowski inequality for arbitrary sigma-finite / s-finite
measures.  This is the measure-generic form of
`Volterra.eLpNorm_integral_le_lintegral_eLpNorm`. -/
theorem eLpNorm_integral_le_lintegral_eLpNorm_general
    {alpha beta E : Type*} [MeasurableSpace alpha] [MeasurableSpace beta]
    {mu : Measure alpha} [SigmaFinite mu] {nu : Measure beta} [SFinite nu]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {F : alpha → beta → E}
    (hF : AEStronglyMeasurable (Function.uncurry F) (mu.prod nu))
    (h_rhs : (∫⁻ s, eLpNorm (fun t => F t s) p mu ∂nu) ≠ ∞) :
    MemLp (fun t => ∫ s, F t s ∂nu) p mu ∧
    eLpNorm (fun t => ∫ s, F t s ∂nu) p mu
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p mu ∂nu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp_top hp1
    rwa [ENNReal.toReal_one] at this
  have hpr0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr1
  have hGmeas : AEMeasurable (Function.uncurry fun t s => ‖F t s‖ₑ) (mu.prod nu) := hF.enorm
  have hmink := lintegral_rpow_lintegral_le_aemeasurable
    (mu := mu) (nu := nu) hpr1 hGmeas
  have hInt : AEStronglyMeasurable (fun t => ∫ s, F t s ∂nu) mu := hF.integral_prod_right'
  have hbound1 : eLpNorm (fun t => ∫ s, F t s ∂nu) p mu
      ≤ (∫⁻ t, (∫⁻ s, ‖F t s‖ₑ ∂nu) ^ p.toReal ∂mu) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hInt]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun t => ?_) (div_nonneg zero_le_one hpr0.le)
    refine ENNReal.rpow_le_rpow ?_ hpr0.le
    exact enorm_integral_le_lintegral_enorm _
  have hbound : eLpNorm (fun t => ∫ s, F t s ∂nu) p mu
      ≤ ∫⁻ s, eLpNorm (fun t => F t s) p mu ∂nu := by
    refine hbound1.trans (hmink.trans (lintegral_mono fun s => ?_))
    by_cases hs : AEStronglyMeasurable (fun t => F t s) mu
    · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hs).ge
    · rw [eLpNorm_of_not_aestronglyMeasurable hs]
      exact le_top
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).2
    (lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr h_rhs)), hbound⟩

/-- Quantitative `L²` continuity of translations for a `C¹` function with `L²` Fréchet
derivative. -/
theorem eLpNorm_translate_sub_self_le {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℂ) (ha : ContDiff ℝ 1 a)
    (hgrad : MemLp (fun eta => ‖fderiv ℝ a eta‖) 2 volume)
    (xi : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun eta => a (eta - xi) - a eta) 2 volume
      ≤ ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
  let V := EuclideanSpace ℝ (Fin d)
  have hDcont : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  have hDmeas : AEStronglyMeasurable (fderiv ℝ a) volume :=
    hDcont.aestronglyMeasurable
  have hDmem : MemLp (fderiv ℝ a) 2 volume :=
    (memLp_norm_iff hDmeas).mp hgrad
  have hFTC : ∀ eta : V,
      a (eta - xi) - a eta =
        ∫ s in Set.Ioc (0 : ℝ) 1, -(fderiv ℝ a (eta - s • xi)) xi := by
    intro eta
    let path : ℝ → ℂ := fun s => a (eta - s • xi)
    have hpath : ContDiff ℝ 1 path := by
      dsimp [path]
      fun_prop
    have hderiv : ∀ s : ℝ,
        deriv path s = -(fderiv ℝ a (eta - s • xi)) xi := by
      intro s
      have hinner : HasDerivAt (fun r : ℝ => eta - r • xi) (-xi) s := by
        simpa using ((hasDerivAt_id s).smul_const xi).const_sub eta
      have hcomp := (ha.differentiable_one (eta - s • xi)).hasFDerivAt.comp_hasDerivAt s hinner
      simpa [path, Function.comp_def] using hcomp.deriv
    have h := intervalIntegral.integral_deriv_of_contDiffOn_Icc hpath.contDiffOn zero_le_one
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    simp_rw [hderiv] at h
    simpa [path] using h.symm
  let nu : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : V → ℝ → ℂ := fun eta s => -(fderiv ℝ a (eta - s • xi)) xi
  have happlyCont : Continuous fun p : V × V => (fderiv ℝ a p.1) p.2 :=
    ha.continuous_fderiv_apply one_ne_zero
  have hargCont : Continuous fun z : V × ℝ => (z.1 - z.2 • xi, xi) := by fun_prop
  have hFcont : Continuous (Function.uncurry F) := by
    simpa [F, Function.uncurry_def, Function.comp_def] using (happlyCont.comp hargCont).neg
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod nu) :=
    hFcont.aestronglyMeasurable
  have hslice : ∀ s : ℝ,
      eLpNorm (fun eta => F eta s) 2 volume
        ≤ ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
    intro s
    have hpoint : ∀ eta : V,
        ‖F eta s‖ ≤ ‖xi‖ * ‖fderiv ℝ a (eta - s • xi)‖ := by
      intro eta
      simpa [F, mul_comm] using (fderiv ℝ a (eta - s • xi)).le_opNorm xi
    have hsCont : Continuous (fun eta : V => F eta s) := by
      change Continuous (Function.uncurry F ∘ fun eta : V => (eta, s))
      exact hFcont.comp (continuous_id.prodMk continuous_const)
    calc
      eLpNorm (fun eta => F eta s) 2 volume
          ≤ eLpNorm (fun eta => ‖xi‖ * ‖fderiv ℝ a (eta - s • xi)‖) 2 volume :=
        eLpNorm_mono_real hsCont.aestronglyMeasurable hpoint
      _ = ENNReal.ofReal ‖xi‖ *
          eLpNorm (fun eta => ‖fderiv ℝ a (eta - s • xi)‖) 2 volume := by
        have hsmul : (fun eta : V => ‖xi‖ * ‖fderiv ℝ a (eta - s • xi)‖)
            = ‖xi‖ • (fun eta : V => ‖fderiv ℝ a (eta - s • xi)‖) := by
          funext eta
          simp [smul_eq_mul]
        rw [hsmul, eLpNorm_const_smul]
        rw [← ofReal_norm_eq_enorm]
        simp only [Real.norm_of_nonneg (norm_nonneg xi)]
        rfl
      _ = ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
        have htrans := eLpNorm_comp_measurePreserving
          (p := (2 : ℝ≥0∞)) hDmeas.norm (measurePreserving_sub_right volume (s • xi))
        change eLpNorm (fun eta : V => ‖fderiv ℝ a (eta - s • xi)‖) 2 volume
          = eLpNorm (fun eta : V => ‖fderiv ℝ a eta‖) 2 volume at htrans
        exact congrArg (fun x => ENNReal.ofReal ‖xi‖ * x) htrans
  have hprofile : (∫⁻ s, eLpNorm (fun eta => F eta s) 2 volume ∂nu)
      ≤ ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
    calc
      (∫⁻ s, eLpNorm (fun eta => F eta s) 2 volume ∂nu)
          ≤ ∫⁻ _s : ℝ,
              ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume ∂nu :=
        lintegral_mono hslice
      _ = ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
        simp [nu, Real.volume_Ioc]
  have hprofile_top : (∫⁻ s, eLpNorm (fun eta => F eta s) 2 volume ∂nu) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hprofile
    exact ENNReal.mul_ne_top (by finiteness) hgrad.eLpNorm_ne_top
  have hmink := eLpNorm_integral_le_lintegral_eLpNorm_general
    (mu := (volume : Measure V)) (nu := nu) (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hFmeas hprofile_top
  calc
    eLpNorm (fun eta => a (eta - xi) - a eta) 2 volume
        = eLpNorm (fun eta => ∫ s, F eta s ∂nu) 2 volume := by
          apply eLpNorm_congr_ae
          filter_upwards with eta
          simpa [nu, F] using hFTC eta
    _ ≤ (∫⁻ s, eLpNorm (fun eta => F eta s) 2 volume ∂nu) := hmink.2
    _ ≤ ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume :=
      hprofile

/-- Quantitative `L²` approximate-identity estimate for an abstract complex kernel.  Only unit
mass, an integrable first absolute moment, and pointwise existence of the original convolution are
used. -/
theorem eLpNorm_kernel_convolution_sub_self_le {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → ℂ} {M : ℝ}
    (hK : Integrable K volume) (hKmass : (∫ xi, K xi) = 1)
    (hKmoment : Integrable (fun xi => ‖K xi‖ * ‖xi‖) volume)
    (hKmoment_le : (∫ xi, ‖K xi‖ * ‖xi‖) ≤ M)
    {a : EuclideanSpace ℝ (Fin d) → ℂ} (ha : ContDiff ℝ 1 a)
    (hgrad : MemLp (fun eta => ‖fderiv ℝ a eta‖) 2 volume)
    (hconv : ∀ eta, Integrable (fun xi => K xi * a (eta - xi)) volume) :
    eLpNorm (fun eta => (∫ xi, K xi * a (eta - xi)) - a eta) 2 volume
      ≤ ENNReal.ofReal M * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
  let V := EuclideanSpace ℝ (Fin d)
  let F : V → V → ℂ := fun eta xi => K xi * (a (eta - xi) - a eta)
  have hKprod : AEStronglyMeasurable (fun z : V × V => K z.2) (volume.prod volume) :=
    hK.aestronglyMeasurable.comp_snd
  have hdiffCont : Continuous fun z : V × V => a (z.1 - z.2) - a z.1 := by
    fun_prop
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    change AEStronglyMeasurable
      ((fun z : V × V => K z.2) * fun z : V × V => a (z.1 - z.2) - a z.1)
      (volume.prod volume)
    exact hKprod.mul hdiffCont.aestronglyMeasurable
  have hslice : ∀ xi : V,
      eLpNorm (fun eta => F eta xi) 2 volume ≤
        ENNReal.ofReal (‖K xi‖ * ‖xi‖) *
          eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
    intro xi
    have hsmul : (fun eta : V => F eta xi)
        = K xi • (fun eta : V => a (eta - xi) - a eta) := by
      funext eta
      simp [F, smul_eq_mul]
    calc
      eLpNorm (fun eta => F eta xi) 2 volume
          = ‖K xi‖ₑ * eLpNorm (fun eta => a (eta - xi) - a eta) 2 volume := by
        rw [hsmul, eLpNorm_const_smul]
      _ ≤ ‖K xi‖ₑ *
          (ENNReal.ofReal ‖xi‖ * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume) :=
        mul_le_mul' le_rfl (eLpNorm_translate_sub_self_le a ha hgrad xi)
      _ = ENNReal.ofReal (‖K xi‖ * ‖xi‖) *
          eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_mul (norm_nonneg (K xi))]
        ring
  have hprofile : (∫⁻ xi, eLpNorm (fun eta => F eta xi) 2 volume ∂volume)
      ≤ ENNReal.ofReal M * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
    calc
      (∫⁻ xi, eLpNorm (fun eta => F eta xi) 2 volume ∂volume)
          ≤ ∫⁻ xi, ENNReal.ofReal (‖K xi‖ * ‖xi‖) *
              eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume ∂volume :=
        lintegral_mono hslice
      _ = (∫⁻ xi, ENNReal.ofReal (‖K xi‖ * ‖xi‖) ∂volume) *
          eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume :=
        lintegral_mul_const' _ _ hgrad.eLpNorm_ne_top
      _ = ENNReal.ofReal (∫ xi, ‖K xi‖ * ‖xi‖) *
          eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
        rw [ofReal_integral_eq_lintegral_ofReal hKmoment]
        exact Filter.Eventually.of_forall fun xi => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      _ ≤ ENNReal.ofReal M * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := by
        gcongr
  have hprofile_top :
      (∫⁻ xi, eLpNorm (fun eta => F eta xi) 2 volume ∂volume) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ hprofile
    exact ENNReal.mul_ne_top (by finiteness) hgrad.eLpNorm_ne_top
  have hmink := eLpNorm_integral_le_lintegral_eLpNorm_general
    (mu := (volume : Measure V)) (nu := (volume : Measure V)) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hFmeas hprofile_top
  have hrepl : ∀ eta : V,
      (∫ xi, K xi * a (eta - xi)) - a eta = ∫ xi, F eta xi := by
    intro eta
    have hconst : Integrable (fun xi => K xi * a eta) volume := hK.mul_const _
    calc
      (∫ xi, K xi * a (eta - xi)) - a eta
          = (∫ xi, K xi * a (eta - xi)) - (∫ xi, K xi) * a eta := by
        rw [hKmass, one_mul]
      _ = (∫ xi, K xi * a (eta - xi)) - (∫ xi, K xi * a eta) := by
        congr 1
        exact (integral_mul_const (μ := volume) (a eta) K).symm
      _ = ∫ xi, (K xi * a (eta - xi) - K xi * a eta) := by
        rw [integral_sub (hconv eta) hconst]
      _ = ∫ xi, F eta xi := by
        apply integral_congr_ae
        filter_upwards with xi
        simp [F, mul_sub]
  calc
    eLpNorm (fun eta => (∫ xi, K xi * a (eta - xi)) - a eta) 2 volume
        = eLpNorm (fun eta => ∫ xi, F eta xi) 2 volume :=
      eLpNorm_congr_ae (Filter.Eventually.of_forall hrepl)
    _ ≤ (∫⁻ xi, eLpNorm (fun eta => F eta xi) 2 volume ∂volume) := hmink.2
    _ ≤ ENNReal.ofReal M * eLpNorm (fun eta => ‖fderiv ℝ a eta‖) 2 volume := hprofile

end FunctionSpaces
