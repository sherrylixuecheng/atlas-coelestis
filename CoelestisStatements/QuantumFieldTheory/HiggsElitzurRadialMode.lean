import CoelestisStatements.QuantumFieldTheory.WilsonElitzurExtensiveSource
import CoelestisShared.RadialHiggsField

/-!
# QF-29 · Elitzur's theorem with matter actions unbounded below (Higgs field with a radial mode)

**Theory.** Elitzur (1975): local gauge symmetry cannot be broken spontaneously. On the
periodic four-dimensional Wilson lattice with a compact gauge group and matter fields, the
expectation of a gauge-variant local observable is bounded by `(exp (|t| K) - 1) M`, a bound
independent of the volume, and so tends to zero with the source strength `t` uniformly in the
volume. Earlier versions (QF-93.14–QF-93.16) required the matter action to be bounded on each
volume, which excludes a Higgs field with a radial mode: its quartic potential makes the action
unbounded below. Here the matter action only needs an integrable Boltzmann factor.

**Setting.** As in `WilsonElitzurUniform`: the periodic lattice `Site l`, a compact matrix gauge
group `g.image` with a probability measure `ν` invariant under left and right multiplication on
every link, matter fields `φ : Site l → X` with a single-site probability `ρ` invariant under the
gauge action, and the weight `exp (-β · wilsonEnergy U + H (U, φ) + t · S (U, φ))`.

**Assumptions** (explicit hypotheses):
* `H` is measurable and invariant under the local gauge transformation at the vertex `v`;
  `exp ∘ H` is integrable for the product reference measure (`hHint`). No bound on `H` is assumed.
* `S` is measurable and bounded on each volume (`|S| ≤ RS`, `RS` may depend on the volume); its
  change under a gauge transformation at `v` is at most `K`, uniformly in the volume (`hSloc`).
  This covers both bounded sources (`K = 2 sup |S|`) and the extensive link source
  `Σ_ℓ Re tr U_ℓ` (`K = 16 (n+1)`, QF-93.9).
* `A` is measurable, `|A| ≤ M`, and its Haar average over the gauge orbit at `v` vanishes.

**Radial Higgs model.** With `φ_x = r_x u_x` (`CoelestisShared.RadialHiggsField`), the action
`κ Σ_{x,μ} r_x r_{x+μ} Re tr (u_x⁻¹ U_{x,μ} u_{x+μ}) - λ Σ_x (r_x² - 1)²` is gauge invariant,
bounded above by `|Site l| (a + a²/(4λ))` with `a = 4 |κ| (n+1)` when `λ > 0`, hence has an
integrable Boltzmann factor for any radial probability distribution, and it is unbounded below.

**Proof sketch.** The joint local transformation preserves the reference measure, the Wilson
energy and `H`, so the orbit oscillation of the log weight is `|t| |S (g_v p) - S p| ≤ |t| K`;
apply the source-removal bound `haar_gauge_source_bound` (QF-139). Integrability uses
`exp (-β E + H + t S) ≤ exp (|β| · 2 |plaquettes| + |t| RS) · exp H`. The upper bound on the
radial action uses `r_x r_y ≤ (r_x² + r_y²)/2`, a translation reindexing of the link sum, and
`a s - λ (s - 1)² ≤ a + a²/(4λ)`.

**Not covered.** The infinite-volume Gibbs state and the order of limits taken on a state (the
bound here is uniform in the volume, which is the finite-volume content), fermionic (Grassmann)
matter, continuum limits, and observables not centred over a local gauge orbit.

Catalogue id QF-29 (proposed QF-93.22–QF-93.27). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Topology YangMills YangMills.Strong
open scoped Classical
open CoelestisShared.RadialHiggsField
namespace Coelestis.QuantumFieldTheory

variable {g : GaugeGroup} {l : ℕ+} {X : Type*} [MulAction g.image X]

/-- Elitzur bound with a matter action that need not be bounded: only an integrable Boltzmann
factor and gauge invariance at `v` are assumed. The source may be extensive. -/
theorem higgs_elitzur_integrable_matter_bound [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (β t : ℝ) (H S A : Configuration g l × (Site l → X) → ℝ) (RS K M : ℝ)
    (hHm : Measurable H) (hSm : Measurable S) (hAm : Measurable A)
    (hGauge : ∀ (a : g.image) (p : Configuration g l × (Site l → X)),
      H (higgsLocalTransform v a p) = H p)
    (hHint : Integrable (fun p => Real.exp (H p)) (higgsMatterMeasure ν ρ))
    (hK : 0 ≤ K) (hSb : ∀ p, |S p| ≤ RS)
    (hSloc : ∀ (a : g.image) (p : Configuration g l × (Site l → X)),
      |S (higgsLocalTransform v a p) - S p| ≤ K)
    (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    |higgsSourcedExpectation ν ρ β t H S A| ≤ (Real.exp (|t| * K) - 1) * M := by
  sorry

/-- Zero-source limit along arbitrary sequences of volumes, couplings, vertices and matter
actions with integrable Boltzmann factors; only the local variation `K` of the sources and the
observable bound `M` are uniform in the volume. -/
theorem higgs_elitzur_integrable_matter_limit [MeasurableSpace X] [MeasurableSMul₂ g.image X]
    (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ)
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β t RS : ℕ → ℝ)
    (H S A : ∀ n, Configuration g (L n) × (Site (L n) → X) → ℝ) (K M : ℝ)
    (hHm : ∀ n, Measurable (H n)) (hSm : ∀ n, Measurable (S n)) (hAm : ∀ n, Measurable (A n))
    (hGauge : ∀ n (a : g.image) (p : Configuration g (L n) × (Site (L n) → X)),
      H n (higgsLocalTransform (v n) a p) = H n p)
    (hHint : ∀ n, Integrable (fun p => Real.exp (H n p)) (higgsMatterMeasure ν ρ))
    (hK : 0 ≤ K) (hSb : ∀ n p, |S n p| ≤ RS n)
    (hSloc : ∀ n (a : g.image) (p : Configuration g (L n) × (Site (L n) → X)),
      |S n (higgsLocalTransform (v n) a p) - S n p| ≤ K)
    (hAb : ∀ n p, |A n p| ≤ M)
    (havg : ∀ n p, (∫ a, A n (higgsLocalTransform (v n) a p) ∂ν) = 0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => higgsSourcedExpectation ν ρ (β n) (t n) (H n) (S n) (A n))
      atTop (𝓝 0) := by
  sorry

/-- Lattice action of a Higgs field `φ_x = r_x u_x` with a radial mode: hopping coupling `κ`
and quartic potential `λ (r² - 1)²`. -/
noncomputable def radialHiggsAction (κ lam : ℝ)
    (p : Configuration g l × (Site l → RadialHiggsValue g)) : ℝ :=
  κ * ∑ e : Site l × Axis,
      radius (p.2 e.1) * radius (p.2 (e.1 + Pi.single e.2 1)) *
        ((angular (p.2 e.1))⁻¹ * p.1 e * angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re -
    lam * ∑ x : Site l, (radius (p.2 x) ^ 2 - 1) ^ 2

/-- The radial Higgs action is invariant under every local gauge transformation. -/
theorem radial_higgs_action_invariant (κ lam : ℝ) (w : Site l) (a : g.image)
    (p : Configuration g l × (Site l → RadialHiggsValue g)) :
    radialHiggsAction κ lam (higgsLocalTransform w a p) = radialHiggsAction κ lam p := by
  sorry

/-- The radial Higgs action is measurable. -/
theorem measurable_radialHiggsAction (κ lam : ℝ) :
    Measurable (radialHiggsAction (g := g) (l := l) κ lam) := by
  sorry

/-- For a positive quartic coupling the radial Higgs action is bounded above on each volume. -/
theorem radial_higgs_action_le (κ lam : ℝ) (hlam : 0 < lam)
    (p : Configuration g l × (Site l → RadialHiggsValue g)) :
    radialHiggsAction κ lam p ≤
      (Fintype.card (Site l) : ℝ) *
        (4 * |κ| * ((g.n + 1 : ℕ) : ℝ) + (4 * |κ| * ((g.n + 1 : ℕ) : ℝ)) ^ 2 / (4 * lam)) := by
  sorry

/-- Elitzur's theorem for the radial Higgs model with the extensive link source
`h · Σ_ℓ Re tr U_ℓ`: Haar angular measure, any radial probability `τ`, positive quartic
coupling; the bound is uniform in the volume. -/
theorem radial_higgs_elitzur_extensive_source_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (β h κ lam : ℝ) (hlam : 0 < lam)
    (A : Configuration g l × (Site l → RadialHiggsValue g) → ℝ) (M : ℝ)
    (hAm : Measurable A) (hAb : ∀ p, |A p| ≤ M)
    (havg : ∀ p, (∫ a, A (higgsLocalTransform v a p) ∂ν) = 0) :
    |higgsSourcedExpectation ν (radialHiggsMeasure ν τ) β h (radialHiggsAction κ lam)
        (fun p => wilsonLinkSource p.1) A| ≤
      (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M := by
  sorry

/-- Zero-source limit for the radial Higgs model with the extensive link source, along any
sequence of volumes, couplings and vertices with `h_n → 0`. -/
theorem radial_higgs_elitzur_extensive_source_limit (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β h κ lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (A : ∀ n, Configuration g (L n) × (Site (L n) → RadialHiggsValue g) → ℝ) (M : ℝ)
    (hAm : ∀ n, Measurable (A n)) (hAb : ∀ n p, |A n p| ≤ M)
    (havg : ∀ n p, (∫ a, A n (higgsLocalTransform (v n) a p) ∂ν) = 0)
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => higgsSourcedExpectation ν (radialHiggsMeasure ν τ) (β n) (h n)
        (radialHiggsAction (κ n) (lam n)) (fun p => wilsonLinkSource p.1) (A n))
      atTop (𝓝 0) := by
  sorry

end Coelestis.QuantumFieldTheory
