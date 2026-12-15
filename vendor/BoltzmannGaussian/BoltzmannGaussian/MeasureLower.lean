import BoltzmannGaussian.Winding
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Positive-measure lower bounds and essential suprema

This file formalizes the measure-theoretic step that a lower bound on a positive-measure
product set yields an essential-supremum lower bound. It prevents replacement of a
positive-measure argument by an invalid single-point argument.
-/

open Filter MeasureTheory

namespace BoltzmannGaussian

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A rectangle has nonzero product measure when both factors have nonzero measure. -/
theorem productSetMeasureNeZero {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set α} {t : Set β} (hμ : μ s ≠ 0) (hν : ν t ≠ 0) :
    (μ.prod ν) (s ×ˢ t) ≠ 0 := by
  rw [Measure.prod_prod]
  exact mul_ne_zero hμ hν

/-- An almost-everywhere lower bound on a set of nonzero measure bounds the global
essential supremum from below. -/
theorem leEssSupOfAeLowerOnPositiveSet {μ : Measure α} {s : Set α}
    {f : α → ENNReal} {c : ENNReal} (hs : μ s ≠ 0)
    (hlower : ∀ᵐ x ∂(μ.restrict s), c ≤ f x) :
    c ≤ essSup f μ := by
  have hupper : ∀ᵐ x ∂(μ.restrict s), f x ≤ essSup f μ :=
    Eventually.filter_mono ae_restrict_le (ENNReal.ae_le_essSup f)
  obtain ⟨x, _hxs, hcx, hxf⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hs (hlower.and hupper)
  exact hcx.trans hxf

/-- Product-set form used by both papers' high-velocity lower bounds. -/
theorem leEssSupOfAeLowerOnPositiveProduct {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set α} {t : Set β} {f : α × β → ENNReal} {c : ENNReal}
    (hμ : μ s ≠ 0) (hν : ν t ≠ 0)
    (hlower : ∀ᵐ z ∂((μ.prod ν).restrict (s ×ˢ t)), c ≤ f z) :
    c ≤ essSup f (μ.prod ν) := by
  exact leEssSupOfAeLowerOnPositiveSet (productSetMeasureNeZero hμ hν) hlower

/-- Open metric balls of positive radius form a nonzero-measure product set whenever
both measures are positive on nonempty open sets. -/
theorem productBallMeasureNeZero [PseudoMetricSpace α] [PseudoMetricSpace β]
    {μ : Measure α} {ν : Measure β} [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [SFinite ν]
    {x : α} {y : β} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (μ.prod ν) (Metric.ball x r ×ˢ Metric.ball y s) ≠ 0 := by
  exact productSetMeasureNeZero
    (ne_of_gt (Metric.measure_ball_pos μ x hr))
    (ne_of_gt (Metric.measure_ball_pos ν y hs))

/-- Ball-product specialization of the essential-supremum lower-bound bridge. -/
theorem leEssSupOfAeLowerOnPositiveBalls [PseudoMetricSpace α] [PseudoMetricSpace β]
    {μ : Measure α} {ν : Measure β} [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [SFinite ν]
    {x : α} {y : β} {r s : ℝ} {f : α × β → ENNReal} {c : ENNReal}
    (hr : 0 < r) (hs : 0 < s)
    (hlower : ∀ᵐ z ∂((μ.prod ν).restrict
      (Metric.ball x r ×ˢ Metric.ball y s)), c ≤ f z) :
    c ≤ essSup f (μ.prod ν) := by
  exact leEssSupOfAeLowerOnPositiveSet (productBallMeasureNeZero hr hs) hlower

end BoltzmannGaussian
