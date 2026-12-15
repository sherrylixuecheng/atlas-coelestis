import BoltzmannGaussian.MeasureLower
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Positive-measure neighborhoods from strict continuous gaps

A strict pointwise kinetic inequality is upgraded to a whole open ball of
positive measure.  This is the reusable topology/measure step needed before any
`L^∞` contradiction or lower bound.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace BoltzmannGaussian

/-- Continuous strict inequality persists on a positive-measure metric ball. -/
theorem exists_positiveMeasureBall_of_continuous_strictGap
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x0 : α} (hgap : g x0 < f x0) :
    ∃ r : ℝ, 0 < r ∧ μ (Metric.ball x0 r) ≠ 0 ∧
      ∀ x ∈ Metric.ball x0 r, g x < f x := by
  have hopen : IsOpen {x | g x < f x} := isOpen_lt hg hf
  have hx : x0 ∈ {x | g x < f x} := hgap
  rcases Metric.isOpen_iff.mp hopen x0 hx with ⟨r, hr, hball⟩
  exact ⟨r, hr, ne_of_gt (Metric.measure_ball_pos μ x0 hr),
    fun x hx => hball hx⟩

/-- Phase-space specialization for a product of open-positive measures. -/
theorem exists_positiveMeasurePhaseBall_of_continuous_strictGap
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [SFinite μ] [SFinite ν]
    {f g : α × β → ℝ} (hf : Continuous f) (hg : Continuous g)
    {z0 : α × β} (hgap : g z0 < f z0) :
    ∃ r : ℝ, 0 < r ∧ (μ.prod ν) (Metric.ball z0 r) ≠ 0 ∧
      ∀ z ∈ Metric.ball z0 r, g z < f z := by
  exact exists_positiveMeasureBall_of_continuous_strictGap (μ.prod ν) hf hg hgap

/-- A continuous strict pointwise gap contradicts an almost-everywhere upper
bound. This is the exact representative-to-a.e. bridge needed by Paper A. -/
theorem not_ae_le_of_continuous_strictGap
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x0 : α} (hgap : g x0 < f x0) :
    ¬ ∀ᵐ x ∂μ, f x ≤ g x := by
  intro hae
  rcases exists_positiveMeasureBall_of_continuous_strictGap μ hf hg hgap with
    ⟨r, _hr, hball, hstrict⟩
  have hballMeas : MeasurableSet (Metric.ball x0 r) := Metric.isOpen_ball.measurableSet
  have hstrictAE : ∀ᵐ x ∂(μ.restrict (Metric.ball x0 r)), g x < f x := by
    filter_upwards [ae_restrict_mem hballMeas] with x hx
    exact hstrict x hx
  have hboth : ∀ᵐ x ∂(μ.restrict (Metric.ball x0 r)),
      f x ≤ g x ∧ g x < f x :=
    (ae_restrict_of_ae hae).and hstrictAE
  obtain ⟨x, _hx, hle, hlt⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hball hboth
  exact (not_lt_of_ge hle) hlt

/-- A continuous strict pointwise gap produces both a positive-measure ball and
an actual velocity/phase `L∞` lower bound. -/
theorem exists_positiveMeasureBall_and_eLpNorm_top_lower_of_continuous_strictGap
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure]
    {f g : α → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x0 : α} (hgap : g x0 < f x0) :
    ∃ r : ℝ, 0 < r ∧ μ (Metric.ball x0 r) ≠ 0 ∧
      (∀ x ∈ Metric.ball x0 r, (f x0 - g x0) / 2 < f x - g x) ∧
      ENNReal.ofReal ((f x0 - g x0) / 2) ≤
        eLpNorm (fun x => f x - g x) ∞ μ := by
  let c := (f x0 - g x0) / 2
  have hc : 0 < c := by
    dsimp [c]
    linarith
  have hshift : g x0 + c < f x0 := by
    dsimp [c]
    linarith
  rcases exists_positiveMeasureBall_of_continuous_strictGap μ hf
      (hg.add continuous_const) hshift with ⟨r, hr, hball, hstrict⟩
  have hpoint : ∀ x ∈ Metric.ball x0 r, c < f x - g x := by
    intro x hx
    have h : g x + c < f x := by simpa using hstrict x hx
    linarith
  refine ⟨r, hr, hball, ?_, ?_⟩
  · simpa [c] using hpoint
  · have hballMeas : MeasurableSet (Metric.ball x0 r) :=
      Metric.isOpen_ball.measurableSet
    have hrestrict : μ.restrict (Metric.ball x0 r) ≠ 0 := by
      intro hz
      have hzuniv := congrArg (fun ν : Measure α => ν Set.univ) hz
      simp at hzuniv
      exact hball hzuniv
    have hconst :
        eLpNorm (fun _ : α => c) ∞ (μ.restrict (Metric.ball x0 r)) =
          ENNReal.ofReal c := by
      rw [eLpNorm_const c (by simp) hrestrict, Real.enorm_eq_ofReal_abs,
        abs_of_pos hc]
      simp
    rw [← hconst]
    calc
      eLpNorm (fun _ : α => c) ∞ (μ.restrict (Metric.ball x0 r)) ≤
          eLpNorm (fun x => f x - g x) ∞
            (μ.restrict (Metric.ball x0 r)) := by
        apply eLpNorm_mono_ae aestronglyMeasurable_const
        filter_upwards [ae_restrict_mem hballMeas] with x hx
        have hcx := hpoint x hx
        have hpos : 0 < f x - g x := hc.trans hcx
        simpa [Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hpos] using hcx.le
      _ ≤ eLpNorm (fun x => f x - g x) ∞ μ :=
        eLpNorm_mono_measure _ Measure.restrict_le_self

/-- A quantitative version of the strict-gap bridge. If the selected
representatives are globally Lipschitz and the displayed point carries a known
lower gap `c`, then the half-gap persists on the explicit ball
`c / (2 * (Kf + Kg + 1))`. The extra `1` keeps the formula nondegenerate when
both Lipschitz constants vanish. -/
theorem quantitative_positiveMeasureBall_and_eLpNorm_top_lower_of_lipschitzGap
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure]
    {f g : α → ℝ} {Kf Kg : NNReal}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    {x0 : α} {c : ℝ} (hc : 0 < c) (hgap : c ≤ f x0 - g x0) :
    let r := c / (2 * ((Kf : ℝ) + (Kg : ℝ) + 1))
    0 < r ∧ μ (Metric.ball x0 r) ≠ 0 ∧
      (∀ x ∈ Metric.ball x0 r, c / 2 < f x - g x) ∧
      ENNReal.ofReal (c / 2) ≤ eLpNorm (fun x => f x - g x) ∞ μ := by
  dsimp only
  let K : ℝ := (Kf : ℝ) + (Kg : ℝ) + 1
  have hK : 0 < K := by
    dsimp [K]
    exact add_pos_of_nonneg_of_pos (add_nonneg Kf.2 Kg.2) one_pos
  have hr : 0 < c / (2 * K) := div_pos hc (mul_pos (by norm_num) hK)
  have hpoint : ∀ x ∈ Metric.ball x0 (c / (2 * K)),
      c / 2 < f x - g x := by
    intro x hx
    have hdist : dist x x0 < c / (2 * K) := by simpa using hx
    have hf' := hf.dist_le_mul x x0
    have hg' := hg.dist_le_mul x x0
    rw [Real.dist_eq] at hf' hg'
    have hflo : f x0 - (Kf : ℝ) * dist x x0 ≤ f x := by
      have hneg := neg_le_of_abs_le hf'
      linarith
    have hghi : g x ≤ g x0 + (Kg : ℝ) * dist x x0 := by
      have hpos := le_of_abs_le hg'
      linarith
    have hsum : ((Kf : ℝ) + (Kg : ℝ)) * dist x x0 < c / 2 := by
      calc
        ((Kf : ℝ) + (Kg : ℝ)) * dist x x0 ≤ K * dist x x0 := by
          apply mul_le_mul_of_nonneg_right
          · dsimp [K]
            linarith
          · exact dist_nonneg
        _ < K * (c / (2 * K)) := mul_lt_mul_of_pos_left hdist hK
        _ = c / 2 := by field_simp [hK.ne']
    nlinarith
  have hball : μ (Metric.ball x0 (c / (2 * K))) ≠ 0 :=
    ne_of_gt (Metric.measure_ball_pos μ x0 hr)
  have hstrict : g x0 < f x0 := by linarith
  have hnormActual :=
    (exists_positiveMeasureBall_and_eLpNorm_top_lower_of_continuous_strictGap
      μ hf.continuous hg.continuous hstrict).choose_spec.2.2.2
  have hhalf : c / 2 ≤ (f x0 - g x0) / 2 := by linarith
  refine ⟨?_, ?_, ?_, (ENNReal.ofReal_le_ofReal hhalf).trans hnormActual⟩
  · simpa [K] using hr
  · simpa [K] using hball
  · simpa [K] using hpoint

end BoltzmannGaussian
