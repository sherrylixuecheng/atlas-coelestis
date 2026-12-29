import CoelestisStatements.QuantumFieldTheory.WilsonElitzurExtensiveSource

/-!
# QF-29 · Elitzur's theorem with matter fields and an extensive source, uniform in the volume

**Theory.** Elitzur (1975): local gauge symmetry cannot be broken spontaneously. In the
finite-volume form proved here: on the periodic four-dimensional Wilson lattice with a compact
gauge group and matter fields, the expectation of a gauge-variant local observable in the
presence of the standard extensive symmetry-breaking source `h · Σ_ℓ Re tr U_ℓ` is bounded by
`(exp (16 (n+1) |h|) - 1) M`, a bound independent of the lattice size; hence it tends to zero
as `h → 0` uniformly in the volume.

**Setting.** The periodic lattice `Site l` of the vendored YangMillsTarget model, a compact
matrix gauge group `g.image` (matrices of size `n + 1`), a probability measure `ν` on it invariant
under left and right multiplication (Haar measure) on every link; matter fields `φ : Site l → X`
valued in a measurable space `X` on which the gauge group acts, with a single-site probability
measure `ρ` invariant under that action; Wilson coupling `β`; the weight
`exp (-β · wilsonEnergy U + H (U, φ) + t · S (U, φ))`.

**Assumptions** (explicit hypotheses):
* `H` (the matter action) is measurable, locally gauge invariant at every vertex, and bounded
  on each volume (`|H| ≤ R`, `R` may depend on the volume).
* `S` (the source) is measurable and bounded on each volume; its change under a gauge
  transformation at the vertex `v` is at most `K`, uniformly in the volume. For the link
  source `Σ_ℓ Re tr U_ℓ` this holds with `K = 16 (n+1)` (QF-93.9).
* `A` is measurable, `|A| ≤ M` uniformly in the volume, and its Haar average over the gauge
  orbit at `v` vanishes.

**Results.**
* `higgs_elitzur_local_source_bound`: the bound `(exp (|t| K) - 1) M` with matter fields under
  the local-variation hypothesis.
* `higgs_link_source_local_variation`: the link source changes by at most `16 (n+1)` under the
  joint link-and-matter transformation at one vertex.
* `higgs_elitzur_extensive_source_bound`: the volume-uniform bound for the extensive source
  `h · Σ_ℓ Re tr U_ℓ` with matter fields.
* `higgs_elitzur_extensive_source_limit`: the zero-source limit along any sequence of volumes,
  couplings, matter actions and vertices with `h_n → 0`.

**Proof sketch.** The joint local transformation preserves the reference measure, the Wilson
energy and the matter action, so the orbit oscillation of the log weight is
`|t| · |S (g_v p) - S p| ≤ |t| K`; apply the source-removal bound `haar_gauge_source_bound`
(QF-139). Integrability uses only the per-volume bounds `R` and `|S| ≤ R_S`.

**Not covered.** The infinite-volume Gibbs state and the order of limits taken on a state (the
bound is uniform in the volume, which is the finite-volume content), matter actions unbounded
on a volume (a Higgs field with a radial mode), fermionic matter, continuum limits.

Catalogue id QF-29 (proposed QF-93.18 to QF-93.21, or propositions of QF-29 itself).
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+} {X : Type*} [MulAction g.image X]

/-- Elitzur bound with matter fields under a local-variation source hypothesis. The source may
be extensive: only its change under a gauge transformation at `v` is bounded uniformly in
volume. -/
theorem higgs_elitzur_local_source_bound [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (β t : ℝ) (H S A : Configuration g l × (Site l → X) → ℝ) (R RS K M : ℝ)
    (hHm : Measurable H) (hSm : Measurable S) (hAm : Measurable A)
    (hGauge : ∀ (w : Site l) (a : g.image) (p : Configuration g l × (Site l → X)),
      H (higgsLocalTransform w a p) = H p)
    (hHb : ∀ p, |H p| ≤ R) (hSb : ∀ p, |S p| ≤ RS) (hK : 0 ≤ K)
    (hSloc : ∀ (a : g.image) (p : Configuration g l × (Site l → X)),
      |S (higgsLocalTransform v a p) - S p| ≤ K)
    (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    |higgsSourcedExpectation ν ρ β t H S A| ≤ (Real.exp (|t| * K) - 1) * M := by
  sorry

/-- The link source changes by at most `16 (n+1)` under the joint link-and-matter gauge
transformation at one vertex, uniformly in the volume. -/
theorem higgs_link_source_local_variation (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → X)) :
    |wilsonLinkSource (higgsLocalTransform v a p).1 - wilsonLinkSource p.1| ≤
      16 * ((g.n + 1 : ℕ) : ℝ) := by
  sorry

/-- Volume-uniform Elitzur bound with matter fields for the extensive source
`h · Σ_ℓ Re tr U_ℓ`. -/
theorem higgs_elitzur_extensive_source_bound [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (β h : ℝ) (H A : Configuration g l × (Site l → X) → ℝ) (R M : ℝ)
    (hHm : Measurable H) (hAm : Measurable A)
    (hGauge : ∀ (w : Site l) (a : g.image) (p : Configuration g l × (Site l → X)),
      H (higgsLocalTransform w a p) = H p)
    (hHb : ∀ p, |H p| ≤ R) (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    |higgsSourcedExpectation ν ρ β h H (fun p => wilsonLinkSource p.1) A| ≤
      (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M := by
  sorry

/-- Elitzur's zero-source limit with matter fields for the extensive source
`h_n · Σ_ℓ Re tr U_ℓ`, along any sequence of periodic volumes, couplings, matter actions and
vertices with `h_n → 0`. -/
theorem higgs_elitzur_extensive_source_limit [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β h : ℕ → ℝ)
    (H A : ∀ n, Configuration g (L n) × (Site (L n) → X) → ℝ) (R : ℕ → ℝ) (M : ℝ)
    (hHm : ∀ n, Measurable (H n)) (hAm : ∀ n, Measurable (A n))
    (hGauge : ∀ n (w : Site (L n)) (a : g.image) (p : Configuration g (L n) × (Site (L n) → X)),
      H n (higgsLocalTransform w a p) = H n p)
    (hHb : ∀ n p, |H n p| ≤ R n) (hAb : ∀ n p, |A n p| ≤ M)
    (havg : ∀ n p, (∫ a, A n (higgsLocalTransform (v n) a p) ∂ν) = 0)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => higgsSourcedExpectation ν ρ (β n) (h n) (H n)
      (fun p => wilsonLinkSource p.1) (A n)) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
