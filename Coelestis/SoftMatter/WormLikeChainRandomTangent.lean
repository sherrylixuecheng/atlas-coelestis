import Coelestis.SoftMatter.WormLikeChain
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Mean-square end-to-end displacement of a continuum random tangent (PS-10)

For a jointly strongly measurable, unit-bounded tangent on a probability
space, the pathwise Bochner contour integral is the end-to-end displacement.
Moving the integral through the real inner product and applying Fubini turns
its expected squared norm into the two-point correlation integral. For an
exponential correlation this is the Kratky–Porod formula. In the planar model
a unit complex tangent whose angle increments are centered Gaussian with
variance 2|s-u|/P has exactly this correlation by the Gaussian characteristic
function. The length P is the correlation decay length. The theorem assumes
the angle process and its increment law. It derives neither a process
existence theorem nor the angle law from the bending Hamiltonian.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function
open scoped RealInnerProductSpace

namespace Coelestis.SoftMatter

set_option maxHeartbeats 600000 in
/-- Fubini identity for a continuum tangent with norm at most one
on the contour, including the inextensible unit-tangent case. -/
theorem randomTangent_meanSq_eq_correlation_integral
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {L : ℝ} (hL : 0 ≤ L)
    (t : ℝ → Ω → E) (ht : StronglyMeasurable (uncurry t))
    (hBound : ∀ s ∈ Icc 0 L, ∀ ω, ‖t s ω‖ ≤ 1) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, t s ω‖ ^ 2 ∂μ) =
      ∫ s in (0 : ℝ)..L, ∫ u in (0 : ℝ)..L, ∫ ω, ⟪t s ω, t u ω⟫ ∂μ := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 L)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc 0 L
  letI : IsFiniteMeasure (μ.prod ν) := Measure.prod.instIsFiniteMeasure μ ν
  letI : IsFiniteMeasure ((μ.prod ν).prod ν) := Measure.prod.instIsFiniteMeasure (μ.prod ν) ν
  have hSupport : ∀ᵐ s ∂ν, s ∈ Ioc 0 L := ae_restrict_mem measurableSet_Ioc
  have hContour (ω : Ω) : Integrable (fun s => t s ω) ν := by
    apply Integrable.of_bound
      ((ht.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable) 1
    filter_upwards [hSupport] with s hs
    exact hBound s (Ioc_subset_Icc_self hs) ω
  have hPath (ω : Ω) :
      ‖∫ s, t s ω ∂ν‖ ^ 2 = ∫ s, ∫ u, ⟪t s ω, t u ω⟫ ∂ν ∂ν := by
    let r := ∫ s, t s ω ∂ν
    simp_rw [integral_inner (hContour ω)]
    change ‖r‖ ^ 2 = ∫ s, ⟪t s ω, r⟫ ∂ν
    rw [← real_inner_self_eq_norm_sq, ← integral_inner (hContour ω) r]
    exact integral_congr_ae (ae_of_all _ fun s => real_inner_comm _ _)
  have hInnerBound (s u : ℝ) (hs : s ∈ Ioc 0 L) (hu : u ∈ Ioc 0 L) (ω : Ω) :
      ‖⟪t s ω, t u ω⟫‖ ≤ 1 :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hBound u (Ioc_subset_Icc_self hu) ω)).trans
        (hBound s (Ioc_subset_Icc_self hs) ω))
  have hDouble (s : ℝ) (hs : s ∈ Ioc 0 L) :
      Integrable (fun z : Ω × ℝ => ⟪t s z.1, t z.2 z.1⟫) (μ.prod ν) := by
    have hm₁ : StronglyMeasurable (fun z : Ω × ℝ => t s z.1) :=
      ht.comp_measurable (measurable_const.prodMk measurable_fst)
    have hm₂ : StronglyMeasurable (fun z : Ω × ℝ => t z.2 z.1) :=
      ht.comp_measurable measurable_swap
    refine Integrable.of_bound (μ := μ.prod ν)
      (f := fun z : Ω × ℝ => ⟪t s z.1, t z.2 z.1⟫) (hm₁.inner hm₂).aestronglyMeasurable 1 ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hSupport] with z hz
    exact hInnerBound s z.2 hs hz z.1
  have hTriple :
      Integrable (fun z : (Ω × ℝ) × ℝ => ⟪t z.1.2 z.1.1, t z.2 z.1.1⟫)
        ((μ.prod ν).prod ν) := by
    have hm₁ : StronglyMeasurable (fun z : (Ω × ℝ) × ℝ => t z.1.2 z.1.1) :=
      ht.comp_measurable (measurable_fst.snd.prodMk measurable_fst.fst)
    have hm₂ : StronglyMeasurable (fun z : (Ω × ℝ) × ℝ => t z.2 z.1.1) :=
      ht.comp_measurable (measurable_snd.prodMk measurable_fst.fst)
    refine Integrable.of_bound (μ := (μ.prod ν).prod ν)
      (f := fun z : (Ω × ℝ) × ℝ => ⟪t z.1.2 z.1.1, t z.2 z.1.1⟫)
      (hm₁.inner hm₂).aestronglyMeasurable 1 ?_
    have hLeft : ∀ᵐ z ∂(μ.prod ν).prod ν, z.1.2 ∈ Ioc 0 L :=
      (Measure.quasiMeasurePreserving_fst (μ := μ.prod ν) (ν := ν)).ae
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hSupport)
    filter_upwards [hLeft,
      (Measure.quasiMeasurePreserving_snd (μ := μ.prod ν) (ν := ν)).ae hSupport] with z hs hu
    exact hInnerBound z.1.2 z.2 hs hu z.1.1
  simp only [intervalIntegral.integral_of_le hL]
  change (∫ ω, ‖∫ s, t s ω ∂ν‖ ^ 2 ∂μ) =
    ∫ s, ∫ u, ∫ ω, ⟪t s ω, t u ω⟫ ∂μ ∂ν ∂ν
  simp_rw [hPath]
  calc
    _ = ∫ s, ∫ ω, ∫ u, ⟪t s ω, t u ω⟫ ∂ν ∂μ ∂ν :=
      integral_integral_swap hTriple.integral_prod_left
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hSupport] with s hs
      exact integral_integral_swap (hDouble s hs)

/-- The Kratky–Porod formula for the actual Bochner end-to-end displacement
of a continuum tangent process with exponential correlation. -/
theorem randomTangent_wlc_meanSq
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (t : ℝ → Ω → E) (ht : StronglyMeasurable (uncurry t))
    (hBound : ∀ s ∈ Icc 0 L, ∀ ω, ‖t s ω‖ ≤ 1)
    (hCorr : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L,
      (∫ ω, ⟪t s ω, t u ω⟫ ∂μ) = Real.exp (-|s - u| / P)) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, t s ω‖ ^ 2 ∂μ) =
      2 * P * L - 2 * P ^ 2 * (1 - Real.exp (-(L / P))) := by
  rw [randomTangent_meanSq_eq_correlation_integral hL t ht hBound]
  exact meanSq_of_tangentCorrelation hP hL _ hCorr

/-- The planar unit tangent encoded as a complex number of modulus one. -/
noncomputable def planarWlcTangent (angle : ℝ) : ℂ :=
  Complex.exp ((angle : ℂ) * Complex.I)

/-- Centered Gaussian planar angle increments of variance 2|s-u|/P
give the Kratky–Porod correlation decay length P. -/
theorem planarWlc_tangent_correlation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : ℝ} (hP : 0 < P) (s u : ℝ) {a b : Ω → ℝ}
    (hLaw : HasLaw (fun ω => a ω - b ω)
      (gaussianReal 0 (Real.toNNReal (2 * |s - u| / P))) μ) :
    (∫ ω, ⟪planarWlcTangent (a ω), planarWlcTangent (b ω)⟫ ∂μ) =
      Real.exp (-|s - u| / P) := by
  let v := Real.toNNReal (2 * |s - u| / P)
  let phase := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
  have hPhase : Continuous phase := by dsimp [phase]; fun_prop
  have hIncrement : Integrable (fun ω => phase (a ω - b ω)) μ := by
    apply Integrable.of_bound (hPhase.measurable.comp_aemeasurable hLaw.aemeasurable).aestronglyMeasurable 1
    exact ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le
  have hInner (ω : Ω) :
      ⟪planarWlcTangent (a ω), planarWlcTangent (b ω)⟫ = (phase (a ω - b ω)).re := by
    rw [real_inner_comm]
    change ((Complex.exp ((a ω : ℂ) * Complex.I)) *
      (starRingEnd ℂ) (Complex.exp ((b ω : ℂ) * Complex.I))).re = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hVar : (v : ℝ) = 2 * |s - u| / P :=
    Real.coe_toNNReal _ (by positivity)
  have hCF : (∫ x, phase x ∂gaussianReal 0 v) =
      (Real.exp (-|s - u| / P) : ℂ) := by
    calc
      _ = MeasureTheory.charFun (gaussianReal 0 v) 1 := by
        rw [MeasureTheory.charFun_apply_real]
        simp [phase]
      _ = _ := by
        rw [charFun_gaussianReal, Complex.ofReal_exp]
        congr 1
        change (1 : ℂ) * 0 * Complex.I - ((v : ℝ) : ℂ) * 1 ^ 2 / 2 =
          ((-|s - u| / P : ℝ) : ℂ)
        rw [hVar]
        push_cast
        ring
  simp_rw [hInner]
  have hReal : (∫ ω, (phase (a ω - b ω)).re ∂μ) =
      (∫ ω, phase (a ω - b ω) ∂μ).re := by
    simpa only [RCLike.re_to_complex] using integral_re hIncrement
  rw [hReal]
  rw [show (∫ ω, phase (a ω - b ω) ∂μ) = ∫ x, phase x ∂gaussianReal 0 v from
    hLaw.integral_comp hPhase.aestronglyMeasurable, hCF, Complex.ofReal_re]

/-- A jointly measurable planar angle process with the prescribed Gaussian
increment laws has the Kratky–Porod mean-square end-to-end displacement. -/
theorem planarWlc_gaussianAngle_meanSq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (angle : ℝ → Ω → ℝ) (hAngle : Measurable (uncurry angle))
    (hLaw : ∀ s ∈ Icc 0 L, ∀ u ∈ Icc 0 L,
      HasLaw (fun ω => angle s ω - angle u ω)
        (gaussianReal 0 (Real.toNNReal (2 * |s - u| / P))) μ) :
    (∫ ω, ‖∫ s in (0 : ℝ)..L, planarWlcTangent (angle s ω)‖ ^ 2 ∂μ) =
      2 * P * L - 2 * P ^ 2 * (1 - Real.exp (-(L / P))) := by
  have hMeas : Measurable planarWlcTangent :=
    (show Continuous planarWlcTangent by unfold planarWlcTangent; fun_prop).measurable
  exact randomTangent_wlc_meanSq hP hL (fun s ω => planarWlcTangent (angle s ω))
    (hMeas.comp hAngle).stronglyMeasurable
    (fun s _ ω => (Complex.norm_exp_ofReal_mul_I (angle s ω)).le)
    (fun s hs u hu => planarWlc_tangent_correlation hP s u (hLaw s hs u hu))

end Coelestis.SoftMatter
