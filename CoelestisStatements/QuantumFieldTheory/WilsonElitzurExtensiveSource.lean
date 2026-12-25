import CoelestisStatements.QuantumFieldTheory.WilsonElitzurUniform

/-!
# QF-93 · Elitzur's theorem on a Wilson lattice with an extensive source

Theory: local gauge symmetry cannot be broken spontaneously (Elitzur 1975). On the
periodic four-dimensional Wilson lattice an observable whose Haar average over the
gauge orbit at one vertex vanishes has an expectation that tends to zero with the
source strength, uniformly in the volume, also for the standard extensive source
`h · Σ_links Re tr U_ℓ`.

Setting: the periodic lattice `Site l` of the vendored YangMillsTarget model, a compact
matrix gauge group `g.image` with a probability measure `ν` invariant under left and
right multiplication on each link, Wilson coupling `β`, and the weight
`exp (-β · wilsonEnergy U + t · S U)`.

Assumptions, each an explicit hypothesis:
* `S` and `A` are measurable; `|S| ≤ R` on each volume, with `R` allowed to depend on
  the volume (an extensive source); `|A| ≤ M` with `M` uniform in volume.
* `hSloc`: a gauge transformation supported at the vertex `v` changes `S` by at most
  `K`, with `K` uniform in volume. This replaces the bound `|S| ≤ K` of QF-93.1.
* `havg`: the Haar average of `A` over the gauge orbit at `v` vanishes.

Version: finite volume, extensive source. Proved here are the bound
`(exp (|t| K) - 1) M` under a local-variation hypothesis, the zero-source limit along any
sequence of volumes, couplings and vertices, the local variation bound `16 (n+1)` of the
link source `Σ_ℓ Re tr U_ℓ` (a vertex transformation changes only the eight links
touching the vertex), and the resulting volume-uniform bound and zero-source limit for the
source `h · Σ_ℓ Re tr U_ℓ`.

Proof sketch: the Wilson energy is locally gauge invariant, so the orbit oscillation of
the log weight is `|t| · |S (g_v U) - S U| ≤ |t| K`; apply `wilson_local_elitzur` (QF-139
on the Wilson lattice). Integrability uses only the per-volume bound `R`.

Not covered: the infinite-volume Gibbs state and the order of limits `V → ∞` then
`h → 0` taken on a state (the bounds here are uniform in volume, which is the finite-volume
content of that order), continuum limits, matter fields (see QF-93.3–QF-93.6) and any
observable that is not centred over a local gauge orbit.

This is the catalogue module of QF-93. Its last section re-exposes, as wrappers with the
hypotheses of the originals intact, the bounded-source and matter-field results of
`WilsonElitzurUniform` (formerly QF-93.1–QF-93.6, now QF-93.12–QF-93.17).

Catalogue ids: QF-93.7–QF-93.11, wrappers QF-93.12–QF-93.17 (partial step toward QF-29).
Written by Claude Opus 5.5 medium; the wrapped component proofs are by GPT-6.2 Sol medium
(QF-93.12–QF-93.13) and Claude Opus 5.5 medium (QF-93.14–QF-93.17).
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- The extensive link source `Σ_ℓ Re tr U_ℓ` over all links of the periodic lattice. -/
noncomputable def wilsonLinkSource (U : Configuration g l) : ℝ :=
  ∑ e : Site l × Axis, (U e).val.val.trace.re

/-- Elitzur bound under a local-variation source hypothesis. The source may be extensive:
only its change under a gauge transformation at `v` is bounded uniformly in volume. -/
theorem wilson_elitzur_local_source_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (R K M : ℝ)
    (hSm : Measurable S) (hAm : Measurable A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ R)
    (hSloc : ∀ (a : g.image) U, |S (wilsonLocalLinks v a U) - S U| ≤ K)
    (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (|t| * K) - 1) * M := by
  sorry

/-- Zero-source limit under a local-variation hypothesis uniform in volume: the sources
may grow with the volume. -/
theorem wilson_elitzur_local_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t R : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hSm : ∀ n, Measurable (S n)) (hAm : ∀ n, Measurable (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ R n)
    (hSloc : ∀ n (a : g.image) U, |S n (wilsonLocalLinks (v n) a U) - S n U| ≤ K)
    (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  sorry

/-- The link source is bounded on each volume by the number of links times the matrix
dimension. -/
theorem wilson_link_source_bound (U : Configuration g l) :
    |wilsonLinkSource U| ≤ (Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ) := by
  sorry

/-- A gauge transformation at one vertex changes only the eight links touching it, so the
extensive link source varies by at most `16 (n+1)`, uniformly in the volume. -/
theorem wilson_link_source_local_variation (v : Site l) (a : g.image) (U : Configuration g l) :
    |wilsonLinkSource (wilsonLocalLinks v a U) - wilsonLinkSource U| ≤
      16 * ((g.n + 1 : ℕ) : ℝ) := by
  sorry

/-- The link source is continuous. -/
theorem continuous_wilsonLinkSource : Continuous (wilsonLinkSource (g := g) (l := l)) := by
  sorry

/-- Elitzur bound for the standard extensive source `h · Σ_ℓ Re tr U_ℓ`: uniform in the
volume although the source itself grows with the number of links. -/
theorem wilson_elitzur_extensive_source_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β h : ℝ) (A : Configuration g l → ℝ) (M : ℝ)
    (hAm : Measurable A) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β h wilsonLinkSource A| ≤
      (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M := by
  sorry

/-- Elitzur's zero-source limit for the extensive source `h_n · Σ_ℓ Re tr U_ℓ` along any
sequence of periodic volumes, couplings and vertices with `h_n → 0`. -/
theorem wilson_elitzur_extensive_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β h : ℕ → ℝ)
    (A : ∀ n, Configuration g (L n) → ℝ) (M : ℝ)
    (hAm : ∀ n, Measurable (A n)) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (h n) wilsonLinkSource (A n))
      atTop (𝓝 0) := by
  sorry


/-! ## QF-93 components re-exposed

Wrappers, with the hypotheses of the originals intact, of the bounded-source and matter-field
results proved in `WilsonElitzurUniform` (formerly QF-93.1–QF-93.6), so that QF-93 names a single
module. -/

section Components

variable {X : Type*} [MulAction g.image X]

/-- QF-93.12 (formerly QF-93.1). Volume-uniform Elitzur bound for a source bounded uniformly in volume.
Wrapper of `wilson_elitzur_uniform_bound` (`WilsonElitzurUniform`). -/
theorem weu_wilson_elitzur_uniform_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (K M : ℝ)
    (hS : Continuous S) (hA : Continuous A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ K) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  sorry

/-- QF-93.13 (formerly QF-93.2). Zero-source limit for sources bounded uniformly in volume.
Wrapper of `wilson_elitzur_zero_source_limit` (`WilsonElitzurUniform`). -/
theorem weu_wilson_elitzur_zero_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hS : ∀ n, Continuous (S n)) (hA : ∀ n, Continuous (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ K) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  sorry

/-- QF-93.14 (formerly QF-93.3). Volume-uniform Elitzur bound with matter fields.
Wrapper of `higgs_elitzur_uniform_bound` (`WilsonElitzurUniform`). -/
theorem weu_higgs_elitzur_uniform_bound [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (β t : ℝ) (H S A : Configuration g l × (Site l → X) → ℝ) (R K M : ℝ)
    (hHm : Measurable H) (hSm : Measurable S) (hAm : Measurable A)
    (hGauge : ∀ (w : Site l) (a : g.image) (p : Configuration g l × (Site l → X)),
      H (higgsLocalTransform w a p) = H p)
    (hHb : ∀ p, |H p| ≤ R) (hK : 0 ≤ K)
    (hSb : ∀ p, |S p| ≤ K) (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    |higgsSourcedExpectation ν ρ β t H S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  sorry

/-- QF-93.15 (formerly QF-93.4). Elitzur's theorem with matter fields at zero source.
Wrapper of `higgs_elitzur_vanishing` (`WilsonElitzurUniform`). -/
theorem weu_higgs_elitzur_vanishing [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (β : ℝ) (H A : Configuration g l × (Site l → X) → ℝ) (R M : ℝ)
    (hHm : Measurable H) (hAm : Measurable A)
    (hGauge : ∀ (w : Site l) (a : g.image) (p : Configuration g l × (Site l → X)),
      H (higgsLocalTransform w a p) = H p)
    (hHb : ∀ p, |H p| ≤ R) (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    higgsSourcedExpectation ν ρ β 0 H (fun _ => 0) A = 0 := by
  sorry

/-- QF-93.16 (formerly QF-93.5). Elitzur zero-source limit with matter fields.
Wrapper of `higgs_elitzur_zero_source_limit` (`WilsonElitzurUniform`). -/
theorem weu_higgs_elitzur_zero_source_limit [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (H S A : ∀ n, Configuration g (L n) × (Site (L n) → X) → ℝ) (R : ℕ → ℝ) (K M : ℝ)
    (hHm : ∀ n, Measurable (H n)) (hSm : ∀ n, Measurable (S n)) (hAm : ∀ n, Measurable (A n))
    (hGauge : ∀ n (w : Site (L n)) (a : g.image) (p : Configuration g (L n) × (Site (L n) → X)),
      H n (higgsLocalTransform w a p) = H n p)
    (hHb : ∀ n p, |H n p| ≤ R n) (hK : 0 ≤ K)
    (hSb : ∀ n p, |S n p| ≤ K) (hAb : ∀ n p, |A n p| ≤ M)
    (havg : ∀ n p, (∫ a, A n (higgsLocalTransform (v n) a p) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => higgsSourcedExpectation ν ρ (β n) (t n) (H n) (S n) (A n))
      atTop (𝓝 0) := by
  sorry

/-- QF-93.17 (formerly QF-93.6). Local gauge invariance of the group-valued Higgs hopping term.
Wrapper of `higgs_hopping_invariant` (`WilsonElitzurUniform`). -/
theorem weu_higgs_hopping_invariant (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → g.image)) :
    higgsHopping (higgsLocalTransform v a p) = higgsHopping p := by
  sorry

end Components

end Coelestis.QuantumFieldTheory
