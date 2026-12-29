import Coelestis.QuantumFieldTheory.WilsonElitzurExtensiveSource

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

/-- First component of the local transformation (proof-only rewriting lemma). -/
private theorem hees_fst (v : Site l) (a : g.image) (p : Configuration g l × (Site l → X)) :
    (higgsLocalTransform v a p).1 = wilsonLocalLinks v a p.1 := rfl

/-- Second component of the local transformation (proof-only rewriting lemma). -/
private theorem hees_snd (v : Site l) (a : g.image) (p : Configuration g l × (Site l → X)) :
    (higgsLocalTransform v a p).2 = matterLocalRotation v a p.2 := rfl

/-- The local transformation is jointly measurable in the group element and the configuration. -/
private theorem hees_transform_measurable [MeasurableSpace X]
    [MeasurableSMul₂ g.image X] (v : Site l) :
    Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      higgsLocalTransform v q.1 q.2) := by
  have hLinksCont : Continuous (fun p : g.image × Configuration g l =>
      wilsonLocalLinks v p.1 p.2) := by
    apply continuous_pi
    intro e
    change Continuous (fun p : g.image × Configuration g l =>
      wilsonLocalRotation v p.1 e.1 * p.2 e *
        (wilsonLocalRotation v p.1 (e.1 + Pi.single e.2 1))⁻¹)
    have hrot (x : Site l) : Continuous (fun p : g.image × Configuration g l =>
        wilsonLocalRotation v p.1 x) := by
      by_cases h : x = v
      · simpa [wilsonLocalRotation, h] using
          (continuous_fst : Continuous (Prod.fst : g.image × Configuration g l → g.image))
      · simpa [wilsonLocalRotation, h] using
          (continuous_const : Continuous (fun _ : g.image × Configuration g l => (1 : g.image)))
    exact ((hrot e.1).mul ((continuous_apply e).comp continuous_snd)).mul (hrot _).inv
  have hLinksM : Measurable (fun p : g.image × Configuration g l =>
      wilsonLocalLinks v p.1 p.2) := hLinksCont.measurable
  have hPair : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      ((q.1, q.2.1) : g.image × Configuration g l)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hLinks0 := hLinksM.comp hPair
  have hLinks : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      wilsonLocalLinks v q.1 q.2.1) := by
    simpa only [Function.comp_def] using hLinks0
  have hrotM (x : Site l) : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      wilsonLocalRotation v q.1 x) := by
    by_cases h : x = v
    · simpa [wilsonLocalRotation, h] using (measurable_fst :
        Measurable (Prod.fst : g.image × (Configuration g l × (Site l → X)) → g.image))
    · simpa [wilsonLocalRotation, h] using (measurable_const :
        Measurable (fun _ : g.image × (Configuration g l × (Site l → X)) => (1 : g.image)))
  have hMatter : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      matterLocalRotation v q.1 q.2.2) := by
    rw [measurable_pi_iff]
    intro x
    have hφ : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) => q.2.2 x) :=
      Measurable.eval (a := x) (measurable_snd.snd :
        Measurable (fun q : g.image × (Configuration g l × (Site l → X)) => q.2.2))
    have h := (hrotM x).fun_smul hφ
    simp only [matterLocalRotation]
    exact h
  refine measurable_fun_prod.2 ⟨?_, ?_⟩
  · simp only [hees_fst]
    exact hLinks
  · simp only [hees_snd]
    exact hMatter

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
  let W (p : Configuration g l × (Site l → X)) :=
    Real.exp (-β * wilsonEnergy p.1 + H p + t * S p)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + R + |t| * RS)
  have hE0 := (YangMills.Controls.wilsonEnergy_measurable g l).comp (measurable_fst :
    Measurable (Prod.fst : Configuration g l × (Site l → X) → Configuration g l))
  have hE : Measurable (fun p : Configuration g l × (Site l → X) => wilsonEnergy p.1) := by
    simpa only [Function.comp_def] using hE0
  have hWM : Measurable W := by
    have h := Real.measurable_exp.comp (((hE.const_mul (-β)).add hHm).add (hSm.const_mul t))
    simpa only [W, Pi.add_apply, Function.comp_def] using h
  have hWB (p : Configuration g l × (Site l → X)) : ‖W p‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < W p from Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hE := YangMills.Controls.wilsonEnergy_bound g l p.1
    have hE' : -β * wilsonEnergy p.1 ≤ |β| * (2 * Fintype.card (Site l × Directions)) := by
      calc -β * wilsonEnergy p.1 ≤ |-β * wilsonEnergy p.1| := le_abs_self _
           _ = |β| * |wilsonEnergy p.1| := by rw [abs_mul, abs_neg]
           _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg β)
    have hH' : H p ≤ R := (le_abs_self _).trans (hHb p)
    have hS' : t * S p ≤ |t| * RS := by
      calc t * S p ≤ |t * S p| := le_abs_self _
           _ = |t| * |S p| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb p) (abs_nonneg t)
    exact add_le_add (add_le_add hE' hH') hS'
  have hW : Integrable W (higgsMatterMeasure ν ρ) :=
    Integrable.of_bound hWM.aestronglyMeasurable B (Eventually.of_forall hWB)
  have hT := hees_transform_measurable (X := X) (g := g) (l := l) v
  have hJ : Integrable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      W (higgsLocalTransform v q.1 q.2) * A (higgsLocalTransform v q.1 q.2))
      (ν.prod (higgsMatterMeasure ν ρ)) := by
    have hJ0 := (hWM.mul hAm).comp hT
    have hJM : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
        W (higgsLocalTransform v q.1 q.2) * A (higgsLocalTransform v q.1 q.2)) := by
      simpa only [Pi.mul_apply, Function.comp_def] using hJ0
    refine Integrable.of_bound hJM.aestronglyMeasurable
      (B * M) (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs (A _)]
    exact mul_le_mul (hWB _) (hAb _) (abs_nonneg _) (Real.exp_pos _).le
  have hI (p : Configuration g l × (Site l → X)) :
      Integrable (fun a => A (higgsLocalTransform v a p)) ν := by
    have hpair : Measurable (fun a : g.image =>
        ((a, p) : g.image × (Configuration g l × (Site l → X)))) :=
      measurable_id.prodMk measurable_const
    have h0 := hAm.comp (hT.comp hpair)
    have hmeas : Measurable (fun a : g.image => A (higgsLocalTransform v a p)) := by
      simpa only [Function.comp_def] using h0
    exact Integrable.of_bound hmeas.aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hAb _)
  letI act : MulAction g.image (Configuration g l × (Site l → X)) :=
    { smul := higgsLocalTransform v
      one_smul := fun p => by
        change higgsLocalTransform v 1 p = p
        refine Prod.ext ?_ ?_
        · funext e
          simp [hees_fst, wilsonLocalLinks, wilsonLocalRotation]
        · funext x
          simp [hees_snd, matterLocalRotation, wilsonLocalRotation]
      mul_smul := higgs_local_mul v }
  have hInv (a : g.image) : MeasurePreserving (higgsLocalTransform (X := X) v a)
      (higgsMatterMeasure ν ρ) (higgsMatterMeasure ν ρ) :=
    higgs_local_measurePreserving v ν ρ hρ a
  unfold higgsSourcedExpectation
  refine haar_gauge_source_bound ν (higgsMatterMeasure ν ρ)
    (fun p => -β * wilsonEnergy p.1 + H p + t * S p) A M (|t| * K)
    hInv hW (integral_exp_pos hW) hJ hI havg hAb (mul_nonneg (abs_nonneg t) hK) ?_
  intro a p
  change |-β * wilsonEnergy (higgsLocalTransform v a p).1 + H (higgsLocalTransform v a p) +
      t * S (higgsLocalTransform v a p) - (-β * wilsonEnergy p.1 + H p + t * S p)| ≤
    |t| * K
  rw [hees_fst, wilson_local_energy, hGauge v a p,
    show -β * wilsonEnergy p.1 + H p + t * S (higgsLocalTransform v a p) -
        (-β * wilsonEnergy p.1 + H p + t * S p) =
        t * (S (higgsLocalTransform v a p) - S p) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_left (hSloc a p) (abs_nonneg t)

/-- The link source changes by at most `16 (n+1)` under the joint link-and-matter gauge
transformation at one vertex, uniformly in the volume. -/
theorem higgs_link_source_local_variation (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → X)) :
    |wilsonLinkSource (higgsLocalTransform v a p).1 - wilsonLinkSource p.1| ≤
      16 * ((g.n + 1 : ℕ) : ℝ) := by
  exact wilson_link_source_local_variation v a p.1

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
  exact higgs_elitzur_local_source_bound v ν ρ hρ β h H (fun p => wilsonLinkSource p.1) A R
    ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ)) (16 * ((g.n + 1 : ℕ) : ℝ)) M
    hHm (continuous_wilsonLinkSource.measurable.comp measurable_fst) hAm hGauge hHb
    (fun p => wilson_link_source_bound p.1) (by positivity)
    (fun a p => higgs_link_source_local_variation v a p) hAb havg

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
  have hd : Tendsto (fun n => |h n| * (16 * ((g.n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h' := continuous_abs.continuousAt.tendsto.comp hh
    simpa [Function.comp_def] using h'.mul_const (16 * ((g.n + 1 : ℕ) : ℝ))
  exact haar_gauge_source_limit _ _ M hd fun n =>
    higgs_elitzur_extensive_source_bound (v n) ν ρ hρ (β n) (h n) (H n) (A n) (R n) M
      (hHm n) (hAm n) (hGauge n) (hHb n) (hAb n) (havg n)

end Coelestis.QuantumFieldTheory
