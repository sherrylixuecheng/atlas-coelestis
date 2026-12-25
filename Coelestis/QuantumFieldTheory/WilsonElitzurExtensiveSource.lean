import Coelestis.QuantumFieldTheory.WilsonElitzurUniform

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

/-- Joint continuity of the local gauge transformation (proof-only). -/
private theorem wilson_local_links_continuous' (v : Site l) :
    Continuous (fun p : g.image × Configuration g l => wilsonLocalLinks v p.1 p.2) := by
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
  let W (U : Configuration g l) := Real.exp (-β * wilsonEnergy U + t * S U)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + |t| * R)
  have hWM : Measurable W :=
    Real.measurable_exp.comp
      (((YangMills.Controls.wilsonEnergy_measurable g l).const_mul _).add (hSm.const_mul _))
  have hWB (U : Configuration g l) : ‖W U‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < W U from Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hE := YangMills.Controls.wilsonEnergy_bound g l U
    have hE' : -β * wilsonEnergy U ≤ |β| * (2 * Fintype.card (Site l × Directions)) := by
      calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
           _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
           _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg β)
    have hS' : t * S U ≤ |t| * R := by
      calc t * S U ≤ |t * S U| := le_abs_self _
           _ = |t| * |S U| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb U) (abs_nonneg t)
    exact add_le_add hE' hS'
  have hW : Integrable W (prior g l ν) :=
    Integrable.of_bound hWM.aestronglyMeasurable B (Eventually.of_forall hWB)
  have hRot := (wilson_local_links_continuous' (g := g) v).measurable
  have hJ : Integrable (fun p : g.image × Configuration g l =>
      W (wilsonLocalLinks v p.1 p.2) * A (wilsonLocalLinks v p.1 p.2)) (ν.prod (prior g l ν)) := by
    refine Integrable.of_bound (((hWM.mul hAm).comp hRot).aestronglyMeasurable)
      (B * M) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (A _)]
    exact mul_le_mul (hWB _) (hAb _) (abs_nonneg _) (Real.exp_pos _).le
  have hI (U : Configuration g l) : Integrable (fun a => A (wilsonLocalLinks v a U)) ν := by
    have hpair := (wilson_local_links_continuous' (g := g) v).comp
      (continuous_id.prodMk continuous_const : Continuous (fun a : g.image => (a, U)))
    exact Integrable.of_bound (hAm.comp hpair.measurable).aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hAb _)
  apply wilson_local_elitzur v ν β (fun U => t * S U) A M (|t| * K)
    hW (integral_exp_pos hW) hJ hI havg hAb (by positivity)
  intro a U
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hSloc a U) (abs_nonneg t)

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
  have hd : Tendsto (fun n => |t n| * K) atTop (𝓝 0) := by
    have ht' := continuous_abs.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using ht'.mul_const K
  exact haar_gauge_source_limit _ _ M hd fun n =>
    wilson_elitzur_local_source_bound (v n) ν (β n) (t n) (S n) (A n) (R n) K M
      (hSm n) (hAm n) hK (hSb n) (hSloc n) (hAb n) (havg n)

/-- The link source is bounded on each volume by the number of links times the matrix
dimension. -/
theorem wilson_link_source_bound (U : Configuration g l) :
    |wilsonLinkSource U| ≤ (Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ) := by
  unfold wilsonLinkSource
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun e _ => YangMills.Controls.trace_bound g _).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]

/-- A gauge transformation at one vertex changes only the eight links touching it, so the
extensive link source varies by at most `16 (n+1)`, uniformly in the volume. -/
theorem wilson_link_source_local_variation (v : Site l) (a : g.image) (U : Configuration g l) :
    |wilsonLinkSource (wilsonLocalLinks v a U) - wilsonLinkSource U| ≤
      16 * ((g.n + 1 : ℕ) : ℝ) := by
  set d : Site l × Axis → ℝ := fun e =>
    (wilsonLocalLinks v a U e).val.val.trace.re - (U e).val.val.trace.re with hd
  set T : Finset (Site l × Axis) :=
    (Finset.univ.image fun μ : Axis => (v, μ)) ∪
      (Finset.univ.image fun μ : Axis => (v - Pi.single μ 1, μ)) with hT
  have hzero : ∀ e ∈ (Finset.univ : Finset (Site l × Axis)), e ∉ T → d e = 0 := by
    intro e _ he
    have h1 : e.1 ≠ v := by
      intro h
      apply he
      refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, ?_⟩)
      exact Prod.ext h.symm rfl
    have h2 : e.1 + Pi.single e.2 1 ≠ v := by
      intro h
      apply he
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e.2, Finset.mem_univ _, ?_⟩)
      exact Prod.ext (eq_sub_of_add_eq h).symm rfl
    have hU : wilsonLocalLinks v a U e = U e := by
      simp [wilsonLocalLinks, wilsonLocalRotation, h1, h2]
    simp [hd, hU]
  have hsum : wilsonLinkSource (wilsonLocalLinks v a U) - wilsonLinkSource U = ∑ e ∈ T, d e := by
    unfold wilsonLinkSource
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_subset (Finset.subset_univ T) hzero).symm
  have hterm (e : Site l × Axis) : |d e| ≤ 2 * ((g.n + 1 : ℕ) : ℝ) := by
    refine (abs_sub _ _).trans ?_
    have h1 := YangMills.Controls.trace_bound g (wilsonLocalLinks v a U e)
    have h2 := YangMills.Controls.trace_bound g (U e)
    linarith
  have hcard : (T.card : ℝ) ≤ 8 := by
    have h : T.card ≤ 8 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 := Finset.card_image_le (s := (Finset.univ : Finset Axis))
        (f := fun μ : Axis => ((v, μ) : Site l × Axis))
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset Axis))
        (f := fun μ : Axis => ((v - Pi.single μ 1, μ) : Site l × Axis))
      simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
      omega
    exact_mod_cast h
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun e _ => hterm e).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : (0 : ℝ) ≤ ((g.n + 1 : ℕ) : ℝ) := by positivity
  nlinarith

/-- The link source is continuous. -/
theorem continuous_wilsonLinkSource : Continuous (wilsonLinkSource (g := g) (l := l)) := by
  unfold wilsonLinkSource
  fun_prop

/-- Elitzur bound for the standard extensive source `h · Σ_ℓ Re tr U_ℓ`: uniform in the
volume although the source itself grows with the number of links. -/
theorem wilson_elitzur_extensive_source_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β h : ℝ) (A : Configuration g l → ℝ) (M : ℝ)
    (hAm : Measurable A) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β h wilsonLinkSource A| ≤
      (Real.exp (|h| * (16 * ((g.n + 1 : ℕ) : ℝ))) - 1) * M :=
  wilson_elitzur_local_source_bound v ν β h wilsonLinkSource A
    ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ)) (16 * ((g.n + 1 : ℕ) : ℝ)) M
    continuous_wilsonLinkSource.measurable hAm (by positivity) wilson_link_source_bound
    (wilson_link_source_local_variation v) hAb havg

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
      atTop (𝓝 0) :=
  wilson_elitzur_local_source_limit ν L v β h
    (fun n => (Fintype.card (Site (L n) × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ))
    (fun n => wilsonLinkSource) A (16 * ((g.n + 1 : ℕ) : ℝ)) M
    (fun _ => continuous_wilsonLinkSource.measurable) hAm (by positivity)
    (fun _ => wilson_link_source_bound) (fun n => wilson_link_source_local_variation (v n))
    hAb havg hh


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
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M :=
  wilson_elitzur_uniform_bound v ν β t S A K M hS hA hK hSb hAb havg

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
    Tendsto (fun n => wilsonSourcedExpectation ν (β n) (t n) (S n) (A n)) atTop (𝓝 0) :=
  wilson_elitzur_zero_source_limit ν L v β t S A K M hS hA hK hSb hAb havg ht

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
    |higgsSourcedExpectation ν ρ β t H S A| ≤ (Real.exp (2 * |t| * K) - 1) * M :=
  higgs_elitzur_uniform_bound v ν ρ hρ β t H S A R K M hHm hSm hAm hGauge hHb hK hSb hAb havg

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
    higgsSourcedExpectation ν ρ β 0 H (fun _ => 0) A = 0 :=
  higgs_elitzur_vanishing v ν ρ hρ β H A R M hHm hAm hGauge hHb hAb havg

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
      atTop (𝓝 0) :=
  higgs_elitzur_zero_source_limit ν ρ hρ L v β t H S A R K M hHm hSm hAm hGauge hHb hK hSb hAb havg ht

/-- QF-93.17 (formerly QF-93.6). Local gauge invariance of the group-valued Higgs hopping term.
Wrapper of `higgs_hopping_invariant` (`WilsonElitzurUniform`). -/
theorem weu_higgs_hopping_invariant (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → g.image)) :
    higgsHopping (higgsLocalTransform v a p) = higgsHopping p :=
  higgs_hopping_invariant v a p

end Components

end Coelestis.QuantumFieldTheory
