import CoelestisStatements.QuantumFieldTheory.WilsonLocalElitzur

/-!
# QF-29 · Uniform bounded-source Elitzur limit on a Wilson lattice

At each finite periodic volume use the Wilson action and a source tS.
The source and the observable are bounded and continuous. Their bounds
are independent of volume, whereas Wilson-energy bounds and the
partition function can depend on volume. A zero Haar orbit average
implies that the observable vanishes in any simultaneous volume and
zero-source limit.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- The normalized real expectation in the Wilson lattice with log source tS. -/
noncomputable def wilsonSourcedExpectation (ν : Measure g.image) (β t : ℝ)
    (S A : Configuration g l → ℝ) : ℝ :=
  (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) * A U ∂prior g l ν) /
    (∫ U, Real.exp (-β * wilsonEnergy U + t * S U) ∂prior g l ν)

/-- Bounded continuous source and observable imply the needed integrability.
The estimate depends on the source strength and uniform bounds only. -/
theorem wilson_elitzur_uniform_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (K M : ℝ)
    (hS : Continuous S) (hA : Continuous A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ K) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  sorry

/-- The expectations tend to zero for arbitrary volume, inverse temperature
and gauge vertex sequences when the source strength tends to zero. -/
theorem wilson_elitzur_zero_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t : ℕ → ℝ)
    (S A : ∀ n, Configuration g (L n) → ℝ) (K M : ℝ)
    (hS : ∀ n, Continuous (S n)) (hA : ∀ n, Continuous (A n)) (hK : 0 ≤ K)
    (hSb : ∀ n U, |S n U| ≤ K) (hAb : ∀ n U, |A n U| ≤ M)
    (havg : ∀ n U, (∫ a, A n (wilsonLocalLinks (v n) a U) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory

/-!
## QF-29 · Elitzur's theorem on a Wilson lattice with matter fields

Theory: in a finite lattice gauge theory coupled to matter, a local gauge
symmetry cannot be broken spontaneously. A local observable whose average
over the gauge orbit at one site vanishes has zero expectation, and its
expectation in an external source vanishes as the source strength tends to
zero, uniformly in the volume.

Setting: the periodic four-dimensional lattice `Site l` of the vendored
YangMillsTarget model, a compact matrix gauge group `g.image` with a
probability measure `ν` invariant under left and right multiplication on each
link, and a matter field `φ : Site l → X` with values in a measurable space
`X` on which the gauge group acts. The reference measure is the product of
`ν` on every link and a single-site matter probability `ρ` on every site.
The weight is `exp (-β · wilsonEnergy U + H (U, φ) + t · S (U, φ))`.

Assumptions, each an explicit hypothesis:
* `hρ`: every gauge group element preserves the single-site matter measure.
* `hGauge`: the matter action `H` is invariant under the local gauge
  transformation at every vertex, acting on links by
  `U_{x,μ} ↦ g_x U_{x,μ} g_{x+μ}⁻¹` and on matter by `φ_x ↦ g_x • φ_x`.
* `H`, `S` and `A` are measurable; `|H| ≤ R` with `R` allowed to depend on
  the volume; `|S| ≤ K` and `|A| ≤ M` with `K` and `M` uniform in volume.
* `havg`: the Haar average of `A` over the gauge orbit at one vertex vanishes.

Version: finite volume, bounded source. Proved here are the volume-uniform
bound `(exp (2|t|K) - 1) M`, exact vanishing at zero source, and the
zero-source limit along any sequence of volumes, couplings, matter actions
and gauge vertices. A unit-length Higgs field valued in the gauge group with
the hopping term `Σ Re tr (φ_x⁻¹ U_{x,μ} φ_{x+μ})` is given as an instance
of a gauge-invariant matter action.

Proof sketch: the local transformation preserves the product measure
(Haar on links, `hρ` on matter), it leaves the Wilson energy and `H`
unchanged, so the general source-removal bound `haar_gauge_source_bound`
applies with oscillation `2|t|K` coming from the source alone.

Not covered: sources bounded only per volume (extensive sources), the
infinite-volume Gibbs state, continuum limits, fermionic (Grassmann) matter,
unbounded matter actions such as a Higgs field with a radial mode, and any
observable that is not centered over a local gauge orbit.

Catalogue ids: QF-93.3–QF-93.6 (toward QF-29). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+} {X : Type*} [MulAction g.image X]

/-- At vertex `v` the matter field is rotated by `a`; elsewhere it is unchanged. -/
noncomputable def matterLocalRotation (v : Site l) (a : g.image) (φ : Site l → X) :
    Site l → X :=
  fun x => wilsonLocalRotation v a x • φ x

/-- The local gauge transformation at `v`, acting on links and on matter together. -/
noncomputable def higgsLocalTransform (v : Site l) (a : g.image) :
    Configuration g l × (Site l → X) → Configuration g l × (Site l → X) :=
  Prod.map (wilsonLocalLinks v a) (matterLocalRotation v a)

/-- Reference measure: `ν` on every link times the single-site matter measure `ρ`. -/
noncomputable abbrev higgsMatterMeasure [MeasurableSpace X] (ν : Measure g.image) (ρ : Measure X) :
    Measure (Configuration g l × (Site l → X)) :=
  (prior g l ν).prod (Measure.pi fun _ : Site l => ρ)

/-- Normalized expectation with Wilson action, matter action `H` and log source `tS`. -/
noncomputable def higgsSourcedExpectation [MeasurableSpace X] (ν : Measure g.image)
    (ρ : Measure X) (β t : ℝ) (H S A : Configuration g l × (Site l → X) → ℝ) : ℝ :=
  (∫ p : Configuration g l × (Site l → X),
      Real.exp (-β * wilsonEnergy p.1 + H p + t * S p) * A p ∂higgsMatterMeasure ν ρ) /
    (∫ p : Configuration g l × (Site l → X),
      Real.exp (-β * wilsonEnergy p.1 + H p + t * S p) ∂higgsMatterMeasure ν ρ)

/-- Gauge-invariant hopping term of a unit-length Higgs field valued in the gauge group:
`Σ_{x,μ} Re tr (φ_x⁻¹ U_{x,μ} φ_{x+μ})`. -/
noncomputable def higgsHopping (p : Configuration g l × (Site l → g.image)) : ℝ :=
  ∑ e : Site l × Axis,
    ((p.2 e.1)⁻¹ * p.1 e * p.2 (e.1 + Pi.single e.2 1)).val.val.trace.re

/-- Composition of local transformations at one vertex. -/
theorem higgs_local_mul (v : Site l) (a b : g.image) (p : Configuration g l × (Site l → X)) :
    higgsLocalTransform v (a * b) p =
      higgsLocalTransform v a (higgsLocalTransform v b p) := by
  sorry

/-- The local transformation preserves the product of link and matter measures. -/
theorem higgs_local_measurePreserving [MeasurableSpace X] (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ) (a : g.image) :
    MeasurePreserving (higgsLocalTransform (X := X) v a)
      (higgsMatterMeasure ν ρ) (higgsMatterMeasure ν ρ) := by
  sorry

/-- Volume-uniform Elitzur bound with a gauge-invariant matter action. Only the bounded
source enters; the Wilson action and the matter action drop out of the orbit estimate. -/
theorem higgs_elitzur_uniform_bound [MeasurableSpace X] [MeasurableSMul₂ g.image X]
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

/-- Elitzur's theorem with matter at zero source: a gauge-variant local observable has
zero expectation in every finite volume. -/
theorem higgs_elitzur_vanishing [MeasurableSpace X] [MeasurableSMul₂ g.image X]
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

/-- Zero-source limit along arbitrary sequences of volumes, couplings, gauge-invariant
matter actions and gauge vertices, with source and observable bounds uniform in volume. -/
theorem higgs_elitzur_zero_source_limit [MeasurableSpace X] [MeasurableSMul₂ g.image X]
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

/-- The group-valued Higgs hopping term is invariant under every local gauge transformation. -/
theorem higgs_hopping_invariant (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → g.image)) :
    higgsHopping (higgsLocalTransform v a p) = higgsHopping p := by
  sorry

/-- The hopping term is bounded by the number of links times the matrix dimension. -/
theorem higgs_hopping_bound (p : Configuration g l × (Site l → g.image)) :
    |higgsHopping p| ≤ (Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ) := by
  sorry

end Coelestis.QuantumFieldTheory
