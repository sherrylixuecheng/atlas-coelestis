import Coelestis.AMOPhysics.FanoConditionalPV

/-!
# AM-28 · Cauchy boundary values with an unbounded continuum

The continuum is a measurable subset of the energy line containing a
finite core around the observation energy. A continuous spectral
density has a symmetric principal value on the core and is integrable
on the remainder of the continuum. The unbounded contribution
converges to the ordinary real tail integral by dominated convergence
away from the observation energy. For the imaginary part, continuity
suffices on a symmetric core and the integrable tail contributes zero.

Catalogue: AM-28. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

private noncomputable def unboundedCauchyKernel (x r : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℂ :=
  (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)

private theorem unbounded_cauchy_kernel_continuous (x r : ℝ) (g : ℝ → ℝ)
    (hr : 0 < r) (hg : Continuous g) : Continuous (unboundedCauchyKernel x r g) := by
  unfold unboundedCauchyKernel
  refine (Complex.continuous_ofReal.comp hg).div (continuous_const.sub Complex.continuous_ofReal)
    (fun u h => ?_)
  have hIm := congrArg Complex.im h
  exact hr.ne' (by simpa using hIm)

set_option maxHeartbeats 600000 in
private theorem unbounded_cauchy_separated_tail (a b x : ℝ) (Ω : Set ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hΩ : MeasurableSet Ω) (hcore : Ioc a b ⊆ Ω)
    (hg : Continuous g) (htail : IntegrableOn g (Ω \ Ioc a b)) :
    let T := Ω \ Ioc a b
    (∀ r : ℝ, 0 < r → (∫ u in Ω, unboundedCauchyKernel x r g u) =
      (∫ u in a..b, unboundedCauchyKernel x r g u) + ∫ u in T, unboundedCauchyKernel x r g u) ∧
    Tendsto (fun r : ℝ => ∫ u in T, unboundedCauchyKernel x r g u) (𝓝[>] 0)
      (𝓝 ((∫ u in T, g u / (x - u) : ℝ) : ℂ)) := by
  intro T
  let μ : Measure ℝ := volume.restrict T
  let δ := min (x - a) (b - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hT : MeasurableSet T := hΩ.diff measurableSet_Ioc
  have hsep (u : ℝ) (hu : u ∈ T) : δ ≤ |x - u| := by
    have hh : ¬ (a < u ∧ u ≤ b) := hu.2
    by_cases hau : u ≤ a
    · rw [abs_of_nonneg (sub_nonneg.mpr (hau.trans ha.le))]
      exact (min_le_left (x - a) (b - x)).trans (sub_le_sub_left hau x)
    · have hbu : b < u := lt_of_not_ge (fun hub => hh ⟨lt_of_not_ge hau, hub⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr (hb.trans hbu).le), neg_sub]
      exact (min_le_right (x - a) (b - x)).trans (sub_le_sub_right hbu.le x)
  have hden (r u : ℝ) (hu : u ∈ T) : δ ≤ ‖(x : ℂ) + (r : ℂ) * I - u‖ := by
    refine (hsep u hu).trans ?_
    simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using
      Complex.abs_re_le_norm ((x : ℂ) + (r : ℂ) * I - u)
  have hmajor : Integrable (fun u => ‖g u‖ / δ) μ := htail.norm.div_const δ
  have hdom (r : ℝ) : ∀ᵐ u ∂μ, ‖unboundedCauchyKernel x r g u‖ ≤ ‖g u‖ / δ := by
    filter_upwards [ae_restrict_mem (μ := volume) hT] with u hu
    rw [unboundedCauchyKernel, norm_div, Complex.norm_real]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hden r u hu)
  have hint (r : ℝ) (hr : 0 < r) : IntegrableOn (unboundedCauchyKernel x r g) T :=
    hmajor.mono' (unbounded_cauchy_kernel_continuous x r g hr hg).aestronglyMeasurable (hdom r)
  constructor
  · intro r hr
    have hdisj : Disjoint (Ioc a b) T := by
      rw [Set.disjoint_left]
      intro u hu htailu
      exact htailu.2 hu
    have hUnion : Ioc a b ∪ T = Ω := by
      rw [union_comm]
      exact sdiff_union_of_subset hcore
    have hf : IntervalIntegrable (unboundedCauchyKernel x r g) volume a b :=
      (unbounded_cauchy_kernel_continuous x r g hr hg).intervalIntegrable a b
    have hfi : IntegrableOn (unboundedCauchyKernel x r g) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha.trans hb).le).1 hf
    rw [← hUnion, setIntegral_union hdisj hT hfi (hint r hr), intervalIntegral.integral_of_le (ha.trans hb).le]
  · have hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        AEStronglyMeasurable (unboundedCauchyKernel x r g) μ := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (unbounded_cauchy_kernel_continuous x r g hr hg).aestronglyMeasurable
    have hpoint : ∀ᵐ u ∂μ, Tendsto (fun r => unboundedCauchyKernel x r g u) (𝓝[>] 0)
        (𝓝 (((g u / (x - u) : ℝ) : ℂ))) := by
      filter_upwards [ae_restrict_mem (μ := volume) hT] with u hu
      have hne : (x : ℂ) + ((0 : ℝ) : ℂ) * I - u ≠ 0 := by
        exact norm_pos_iff.mp (hδ.trans_le (hden 0 u hu))
      have hcont : Continuous (fun r : ℝ => (x : ℂ) + (r : ℂ) * I - u) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
      have hp : ContinuousAt (fun r : ℝ => unboundedCauchyKernel x r g u) 0 := by
        unfold unboundedCauchyKernel
        exact continuousAt_const.div hcont.continuousAt hne
      have hval : unboundedCauchyKernel x 0 g u = ((g u / (x - u) : ℝ) : ℂ) := by
        simp [unboundedCauchyKernel, Complex.ofReal_div, Complex.ofReal_sub]
      simpa only [hval] using hp.tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto (fun r : ℝ => ∫ u, unboundedCauchyKernel x r g u ∂μ) (𝓝[>] 0)
      (𝓝 ((∫ u, g u / (x - u) ∂μ : ℝ) : ℂ))
    rw [← integral_complex_ofReal]
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u => ‖g u‖ / δ) hmeas (Eventually.of_forall hdom) hmajor hpoint

/-- Add the ordinary separated tail to the finite-core Cauchy boundary value. -/
theorem fano_unbounded_cauchy_boundary (a b x P : ℝ) (Ω : Set ℝ) (g : ℝ → ℝ)
    (ha : a < x) (hb : x < b) (hΩ : MeasurableSet Ω) (hcore : Ioc a b ⊆ Ω)
    (hg : Continuous g) (htail : IntegrableOn g (Ω \ Ioc a b))
    (hPV : fanoFiniteBandPV a b x g P) :
    Tendsto (fun r : ℝ => ∫ u in Ω, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u))
      (𝓝[>] 0) (𝓝 (((P + ∫ u in Ω \ Ioc a b, g u / (x - u) : ℝ) : ℂ) -
        ((Real.pi * g x : ℝ) : ℂ) * I)) := by
  obtain ⟨hsplit, htailLim⟩ := unbounded_cauchy_separated_tail a b x Ω g ha hb hΩ hcore hg htail
  have hcoreLim := fano_band_boundary_conditional_pv a b x P g ha hb hg hPV
  have hsum := hcoreLim.add htailLim
  have hvalue : ((P : ℂ) - ((Real.pi * g x : ℝ) : ℂ) * I) +
      ((∫ u in Ω \ Ioc a b, g u / (x - u) : ℝ) : ℂ) =
      (((P + ∫ u in Ω \ Ioc a b, g u / (x - u) : ℝ) : ℂ) -
        ((Real.pi * g x : ℝ) : ℂ) * I) := by
    push_cast
    ring
  rw [hvalue] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact (hsplit r hr).symm

private theorem unbounded_cauchy_neg_im_kernel (x r : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    -(unboundedCauchyKernel x r g u).im = g u * r / ((x - u) ^ 2 + r ^ 2) := by
  simp only [unboundedCauchyKernel, Complex.div_im, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero, zero_div, zero_sub, sq, neg_neg]

private theorem unbounded_cauchy_symmetric_core_imag (x D : ℝ) (g : ℝ → ℝ)
    (hD : 0 < D) (hg : Continuous g) :
    Tendsto (fun r : ℝ => -((∫ u in x - D..x + D, unboundedCauchyKernel x r g u).im))
      (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
  let h (u : ℝ) := (g u + g (x + x - u)) / 2
  have hh : Continuous h :=
    (hg.add (hg.comp (continuous_const.sub continuous_id))).div_const 2
  have hSym (u : ℝ) : h (x + x - u) = h u := by
    dsimp [h]
    rw [show x + x - (x + x - u) = u by ring, add_comm (g (x + x - u)) (g u)]
  have hAt : h x = g x := by
    dsimp [h]
    rw [show x + x - x = x by ring]
    ring
  have hPV : fanoFiniteBandPV (x - D) (x + D) x h 0 := by
    let Q (u : ℝ) := h u / (x - u)
    change Tendsto (fun s : ℝ => (∫ u in x - D..x - s, Q u) + ∫ u in x + s..x + D, Q u)
      (𝓝[>] 0) (𝓝 0)
    apply tendsto_const_nhds.congr'
    filter_upwards with s
    have href : (∫ u in x - D..x - s, Q u) = ∫ u in x + s..x + D, Q (x + x - u) := by
      simpa only [show x + x - (x + D) = x - D by ring, show x + x - (x + s) = x - s by ring]
        using (intervalIntegral.integral_comp_sub_left (f := Q) (a := x + s) (b := x + D)
          (x + x)).symm
    have hodd (u : ℝ) : Q (x + x - u) = -Q u := by
      simp only [Q, hSym, show x - (x + x - u) = -(x - u) by ring, div_neg]
    rw [href]
    simp only [hodd, intervalIntegral.integral_neg, neg_add_cancel]
  have hlim := fano_band_boundary_conditional_pv (x - D) (x + D) x 0 h
    (by linarith) (by linarith) hh hPV
  have hImagLim : Tendsto (fun r : ℝ => -((∫ u in x - D..x + D,
      unboundedCauchyKernel x r h u).im)) (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
    have H := ((Complex.continuous_im.tendsto _).comp hlim).neg
    simpa [unboundedCauchyKernel, hAt, Complex.mul_im] using H
  apply hImagLim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let J (w : ℝ → ℝ) (u : ℝ) := -(unboundedCauchyKernel x r w u).im
  have hJ (w : ℝ → ℝ) (hw : Continuous w) : Continuous (J w) :=
    (Complex.continuous_im.comp (unbounded_cauchy_kernel_continuous x r w hr hw)).neg
  have hprojection (w : ℝ → ℝ) (hw : Continuous w) :
      -((∫ u in x - D..x + D, unboundedCauchyKernel x r w u).im) =
        ∫ u in x - D..x + D, J w u := by
    rw [show (∫ u in x - D..x + D, J w u) =
        -(∫ u in x - D..x + D, Complex.imCLM (unboundedCauchyKernel x r w u)) by
      exact intervalIntegral.integral_neg]
    rw [Complex.imCLM.intervalIntegral_comp_comm
      ((unbounded_cauchy_kernel_continuous x r w hr hw).intervalIntegrable _ _)]
    rfl
  rw [hprojection h hh, hprojection g hg]
  have hpoint (u : ℝ) : J h u = (J g u + J g (x + x - u)) / 2 := by
    simp only [J, unbounded_cauchy_neg_im_kernel,
      show x - (x + x - u) = -(x - u) by ring, neg_sq]
    dsimp [h]
    ring
  have href : (∫ u in x - D..x + D, J g (x + x - u)) = ∫ u in x - D..x + D, J g u := by
    simpa only [show x + x - (x + D) = x - D by ring, show x + x - (x - D) = x + D by ring]
      using intervalIntegral.integral_comp_sub_left (f := J g) (a := x - D) (b := x + D)
        (x + x)
  calc
    _ = ∫ u in x - D..x + D, (J g u + J g (x + x - u)) / 2 :=
      intervalIntegral.integral_congr (fun u _ => hpoint u)
    _ = _ := by
      have hRefCont : Continuous (fun u : ℝ => J g (x + x - u)) :=
        (hJ g hg).comp (continuous_const.sub continuous_id)
      have hJint : IntervalIntegrable (J g) volume (x - D) (x + D) :=
        (hJ g hg).intervalIntegrable _ _
      have hRefInt : IntervalIntegrable (fun u : ℝ => J g (x + x - u)) volume
          (x - D) (x + D) := hRefCont.intervalIntegrable _ _
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hJint hRefInt, href]
      ring

/-- The imaginary boundary value with continuous core data and an integrable tail. -/
theorem fano_unbounded_cauchy_imag_limit (x D : ℝ) (Ω : Set ℝ) (g : ℝ → ℝ)
    (hD : 0 < D) (hΩ : MeasurableSet Ω) (hcore : Ioc (x - D) (x + D) ⊆ Ω)
    (hg : Continuous g) (htail : IntegrableOn g (Ω \ Ioc (x - D) (x + D))) :
    Tendsto (fun r : ℝ => -((∫ u in Ω, (g u : ℂ) / ((x : ℂ) + (r : ℂ) * I - u)).im))
      (𝓝[>] 0) (𝓝 (Real.pi * g x)) := by
  have ha : x - D < x := by linarith
  have hb : x < x + D := by linarith
  obtain ⟨hsplit, htailLim⟩ :=
    unbounded_cauchy_separated_tail (x - D) (x + D) x Ω g ha hb hΩ hcore hg htail
  have hcoreLim := unbounded_cauchy_symmetric_core_imag x D g hD hg
  have htailImag : Tendsto (fun r : ℝ => -((∫ u in Ω \ Ioc (x - D) (x + D),
      unboundedCauchyKernel x r g u).im)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_im.tendsto _).comp htailLim).neg
  have hsum := hcoreLim.add htailImag
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  change -(∫ u in x - D..x + D, unboundedCauchyKernel x r g u).im +
    -(∫ u in Ω \ Ioc (x - D) (x + D), unboundedCauchyKernel x r g u).im =
      -(∫ u in Ω, unboundedCauchyKernel x r g u).im
  rw [hsplit r hr, Complex.add_im]
  ring

end Coelestis.AMOPhysics
