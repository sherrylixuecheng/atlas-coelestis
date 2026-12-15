import BoltzmannGaussian.MeasureLower
import BoltzmannGaussian.QuantifierClosure

/-!
# Prepared-data and neighborhood closure

Scalar and topological steps used in Paper A's fixed-remainder construction and
prepared-tail application.
-/

open Filter Topology Set MeasureTheory

namespace BoltzmannGaussian

/-- Abstract two-region positivity argument: a possibly negative correction is
absorbed either by the base profile or by the added tail. -/
theorem twoRegionPreparedPositivity
    {base correction tail error : ℝ}
    (hbase : 0 ≤ base) (htail : 0 ≤ tail)
    (hcorrection : -error ≤ correction)
    (hregion : error ≤ base ∨ error ≤ tail) :
    0 ≤ base + correction + tail := by
  rcases hregion with hbaseAbsorb | htailAbsorb
  · linarith
  · linarith

/-- A compact-region perturbation smaller than half a positive base remains
positive. -/
theorem compactPreparedPositivity
    {base correction lower : ℝ}
    (hlower : 0 < lower) (hbase : lower ≤ base)
    (hcorrection : |correction| ≤ lower / 2) :
    0 < base + correction := by
  have hcorr0 : -(lower / 2) ≤ correction := (abs_le.mp hcorrection).1
  have hcorr : -lower / 2 ≤ correction := by linarith
  linarith

/-- A correction that is `o` of a positive leading tail leaves at least half of
that tail along all sufficiently large indices. -/
theorem leadingTailSurvivesVanishingRelativeCorrection
    {ι : Type*} {l : Filter ι}
    {leading correction : ι → ℝ}
    (hleading : ∀ i, 0 < leading i)
    (hrelative : Tendsto (fun i => correction i / leading i) l (𝓝 0)) :
    ∀ᶠ i in l, leading i / 2 ≤ leading i + correction i := by
  have hratio : ∀ᶠ i in l, -(1 / 2 : ℝ) < correction i / leading i :=
    hrelative.eventually (Ioi_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0))
  filter_upwards [hratio] with i hi
  have hpos := hleading i
  have hmul : (-(1 / 2 : ℝ)) * leading i < correction i :=
    (lt_div_iff₀ hpos).1 hi
  linarith

/-- Continuity turns a strict pointwise lower bound into a neighborhood lower
bound. -/
theorem continuousPositiveNeighborhood
    {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {x : X} {c : ℝ}
    (hf : ContinuousAt f x) (hc : c < f x) :
    ∀ᶠ y in 𝓝 x, c < f y :=
  hf (Ioi_mem_nhds hc)

/-- Metric form of the preceding neighborhood statement. -/
theorem existsPositiveBallOfContinuous
    {X : Type*} [PseudoMetricSpace X]
    {f : X → ℝ} {x : X} {c : ℝ}
    (hf : ContinuousAt f x) (hc : c < f x) :
    ∃ r > 0, ∀ y ∈ Metric.ball x r, c < f y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (continuousPositiveNeighborhood hf hc)
  exact ⟨r, hr, fun y hy => hball hy⟩

/-- Under an open-positive Borel measure, the ball produced by continuity has
positive measure. -/
theorem existsPositiveMeasureBallOfContinuous
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure]
    {f : X → ℝ} {x : X} {c : ℝ}
    (hf : ContinuousAt f x) (hc : c < f x) :
    ∃ r > 0,
      μ (Metric.ball x r) ≠ 0 ∧
      ∀ y ∈ Metric.ball x r, c ≤ f y := by
  obtain ⟨r, hr, hlower⟩ := existsPositiveBallOfContinuous hf hc
  exact ⟨r, hr, (Metric.measure_ball_pos μ x hr).ne', fun y hy => (hlower y hy).le⟩

end BoltzmannGaussian
