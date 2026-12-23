import Coelestis.QuantumFieldTheory.WilsonLocalElitzur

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

private theorem wilson_local_links_continuous (v : Site l) :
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

/-- Bounded continuous source and observable imply the needed integrability.
The estimate depends on the source strength and uniform bounds only. -/
theorem wilson_elitzur_uniform_bound (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (β t : ℝ) (S A : Configuration g l → ℝ) (K M : ℝ)
    (hS : Continuous S) (hA : Continuous A) (hK : 0 ≤ K)
    (hSb : ∀ U, |S U| ≤ K) (hAb : ∀ U, |A U| ≤ M)
    (havg : ∀ U, (∫ a, A (wilsonLocalLinks v a U) ∂ν) = 0) :
    |wilsonSourcedExpectation ν β t S A| ≤ (Real.exp (2 * |t| * K) - 1) * M := by
  let W (U : Configuration g l) := Real.exp (-β * wilsonEnergy U + t * S U)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + |t| * K)
  have hWM : Measurable W :=
    Real.measurable_exp.comp
      (((YangMills.Controls.wilsonEnergy_measurable g l).const_mul _).add
        (hS.measurable.const_mul _))
  have hWB (U : Configuration g l) : ‖W U‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < W U from Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hE := YangMills.Controls.wilsonEnergy_bound g l U
    have hE' : -β * wilsonEnergy U ≤ |β| * (2 * Fintype.card (Site l × Directions)) := by
      calc -β * wilsonEnergy U ≤ |-β * wilsonEnergy U| := le_abs_self _
           _ = |β| * |wilsonEnergy U| := by rw [abs_mul, abs_neg]
           _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg β)
    have hS' : t * S U ≤ |t| * K := by
      calc t * S U ≤ |t * S U| := le_abs_self _
           _ = |t| * |S U| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb U) (abs_nonneg t)
    exact add_le_add hE' hS'
  have hW : Integrable W (prior g l ν) :=
    Integrable.of_bound hWM.aestronglyMeasurable B (Eventually.of_forall hWB)
  have hRot := wilson_local_links_continuous (g := g) v
  have hJ : Integrable (fun p : g.image × Configuration g l =>
      W (wilsonLocalLinks v p.1 p.2) * A (wilsonLocalLinks v p.1 p.2)) (ν.prod (prior g l ν)) := by
    refine Integrable.of_bound (((hWM.mul hA.measurable).comp hRot.measurable).aestronglyMeasurable)
      (B * M) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs (A _)]
    exact mul_le_mul (hWB _) (hAb _) (abs_nonneg _) (Real.exp_pos _).le
  have hI (U : Configuration g l) : Integrable (fun a => A (wilsonLocalLinks v a U)) ν := by
    have hcont := hA.comp (hRot.comp (continuous_id.prodMk continuous_const :
      Continuous (fun a : g.image => (a, U))))
    exact Integrable.of_bound hcont.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hAb _)
  apply wilson_local_elitzur v ν β (fun U => t * S U) A M (2 * |t| * K)
    hW (integral_exp_pos hW) hJ hI havg hAb (by positivity)
  intro a U
  rw [← mul_sub, abs_mul]
  calc |t| * |S (wilsonLocalLinks v a U) - S U| ≤ |t| * (K + K) := by
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
         have htri := abs_sub_le (S (wilsonLocalLinks v a U)) 0 (S U)
         rw [sub_zero, zero_sub, abs_neg] at htri
         exact htri.trans (add_le_add (hSb _) (hSb _))
       _ = 2 * |t| * K := by ring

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
  have hd : Tendsto (fun n => 2 * |t n| * K) atTop (𝓝 0) := by
    have ht' := continuous_abs.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using (ht'.const_mul (2 : ℝ)).mul_const K
  exact haar_gauge_source_limit _ _ M hd fun n =>
    wilson_elitzur_uniform_bound (v n) ν (β n) (t n) (S n) (A n) K M
      (hS n) (hA n) hK (hSb n) (hAb n) (havg n)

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

/-- First component of the local transformation (proof-only rewriting lemma). -/
private theorem higgsLocalTransform_fst (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → X)) :
    (higgsLocalTransform v a p).1 = wilsonLocalLinks v a p.1 := rfl

/-- Second component of the local transformation (proof-only rewriting lemma). -/
private theorem higgsLocalTransform_snd (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → X)) :
    (higgsLocalTransform v a p).2 = matterLocalRotation v a p.2 := rfl

/-- Composition of local transformations at one vertex. -/
theorem higgs_local_mul (v : Site l) (a b : g.image) (p : Configuration g l × (Site l → X)) :
    higgsLocalTransform v (a * b) p =
      higgsLocalTransform v a (higgsLocalTransform v b p) := by
  have hm (x : Site l) : wilsonLocalRotation v (a * b) x =
      wilsonLocalRotation v a x * wilsonLocalRotation v b x := by
    by_cases h : x = v <;> simp [wilsonLocalRotation, h]
  refine Prod.ext ?_ ?_
  · simp only [higgsLocalTransform_fst]
    exact wilson_local_mul v a b p.1
  · funext x
    simp only [higgsLocalTransform_snd, matterLocalRotation, hm, mul_smul]

/-- The local transformation preserves the product of link and matter measures. -/
theorem higgs_local_measurePreserving [MeasurableSpace X] (v : Site l) (ν : Measure g.image)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    (ρ : Measure X) [IsProbabilityMeasure ρ]
    (hρ : ∀ a : g.image, MeasurePreserving (fun y : X => a • y) ρ ρ) (a : g.image) :
    MeasurePreserving (higgsLocalTransform (X := X) v a)
      (higgsMatterMeasure ν ρ) (higgsMatterMeasure ν ρ) := by
  have hLinks : MeasurePreserving (wilsonLocalLinks v a) (prior g l ν) (prior g l ν) := by
    let left : Configuration g l := fun e => wilsonLocalRotation v a e.1
    let right : Configuration g l := fun e => (wilsonLocalRotation v a (e.1 + Pi.single e.2 1))⁻¹
    let μ : Measure (Configuration g l) := prior g l ν
    have hLeft : MeasurePreserving (fun U : Configuration g l => left * U) μ μ :=
      measurePreserving_mul_left (G := Configuration g l) μ left
    have hRight : MeasurePreserving (fun U : Configuration g l => U * right) μ μ :=
      measurePreserving_mul_right (G := Configuration g l) μ right
    change MeasurePreserving (fun U : Configuration g l => (left * U) * right) μ μ
    exact hRight.comp hLeft
  have hMatter : MeasurePreserving (matterLocalRotation (X := X) v a)
      (Measure.pi fun _ : Site l => ρ) (Measure.pi fun _ : Site l => ρ) := by
    have h := measurePreserving_pi (fun _ : Site l => ρ) (fun _ : Site l => ρ)
      (fun x => hρ (wilsonLocalRotation v a x))
    exact h
  have h := hLinks.prod hMatter
  exact h

/-- The local transformation is jointly measurable in the group element and the configuration. -/
private theorem higgs_local_transform_measurable [MeasurableSpace X]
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
  · simp only [higgsLocalTransform_fst]
    exact hLinks
  · simp only [higgsLocalTransform_snd]
    exact hMatter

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
  let W (p : Configuration g l × (Site l → X)) :=
    Real.exp (-β * wilsonEnergy p.1 + H p + t * S p)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + R + |t| * K)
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
    have hS' : t * S p ≤ |t| * K := by
      calc t * S p ≤ |t * S p| := le_abs_self _
           _ = |t| * |S p| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb p) (abs_nonneg t)
    exact add_le_add (add_le_add hE' hH') hS'
  have hW : Integrable W (higgsMatterMeasure ν ρ) :=
    Integrable.of_bound hWM.aestronglyMeasurable B (Eventually.of_forall hWB)
  have hT := higgs_local_transform_measurable (X := X) (g := g) (l := l) v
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
          simp [higgsLocalTransform_fst, wilsonLocalLinks, wilsonLocalRotation]
        · funext x
          simp [higgsLocalTransform_snd, matterLocalRotation, wilsonLocalRotation]
      mul_smul := higgs_local_mul v }
  have hInv (a : g.image) : MeasurePreserving (higgsLocalTransform (X := X) v a)
      (higgsMatterMeasure ν ρ) (higgsMatterMeasure ν ρ) :=
    higgs_local_measurePreserving v ν ρ hρ a
  unfold higgsSourcedExpectation
  refine haar_gauge_source_bound ν (higgsMatterMeasure ν ρ)
    (fun p => -β * wilsonEnergy p.1 + H p + t * S p) A M (2 * |t| * K)
    hInv hW (integral_exp_pos hW) hJ hI havg hAb (by positivity) ?_
  intro a p
  change |-β * wilsonEnergy (higgsLocalTransform v a p).1 + H (higgsLocalTransform v a p) +
      t * S (higgsLocalTransform v a p) - (-β * wilsonEnergy p.1 + H p + t * S p)| ≤
    2 * |t| * K
  rw [higgsLocalTransform_fst, wilson_local_energy, hGauge v a p,
    show -β * wilsonEnergy p.1 + H p + t * S (higgsLocalTransform v a p) -
        (-β * wilsonEnergy p.1 + H p + t * S p) =
        t * (S (higgsLocalTransform v a p) - S p) by ring,
    abs_mul]
  calc |t| * |S (higgsLocalTransform v a p) - S p| ≤ |t| * (K + K) := by
         apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
         have htri := abs_sub_le (S (higgsLocalTransform v a p)) 0 (S p)
         rw [sub_zero, zero_sub, abs_neg] at htri
         exact htri.trans (add_le_add (hSb _) (hSb _))
       _ = 2 * |t| * K := by ring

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
  have h := higgs_elitzur_uniform_bound v ν ρ hρ β 0 H (fun _ => 0) A R 0 M
    hHm measurable_const hAm hGauge hHb le_rfl (fun _ => by simp) hAb havg
  exact abs_eq_zero.mp (le_antisymm (by simpa using h) (abs_nonneg _))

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
  have hd : Tendsto (fun n => 2 * |t n| * K) atTop (𝓝 0) := by
    have ht' := continuous_abs.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using (ht'.const_mul (2 : ℝ)).mul_const K
  exact haar_gauge_source_limit _ _ M hd fun n =>
    higgs_elitzur_uniform_bound (v n) ν ρ hρ (β n) (t n) (H n) (S n) (A n) (R n) K M
      (hHm n) (hSm n) (hAm n) (hGauge n) (hHb n) hK (hSb n) (hAb n) (havg n)

/-- The group-valued Higgs hopping term is invariant under every local gauge transformation. -/
theorem higgs_hopping_invariant (v : Site l) (a : g.image)
    (p : Configuration g l × (Site l → g.image)) :
    higgsHopping (higgsLocalTransform v a p) = higgsHopping p := by
  have key : ∀ r s φx φy u : g.image,
      (r * φx)⁻¹ * (r * u * s⁻¹) * (s * φy) = φx⁻¹ * u * φy := by
    intro r s φx φy u
    group
  unfold higgsHopping
  apply Finset.sum_congr rfl
  intro e _
  simp only [higgsLocalTransform_fst, higgsLocalTransform_snd, matterLocalRotation,
    wilsonLocalLinks, smul_eq_mul]
  rw [key]

/-- The hopping term is bounded by the number of links times the matrix dimension. -/
theorem higgs_hopping_bound (p : Configuration g l × (Site l → g.image)) :
    |higgsHopping p| ≤ (Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ) := by
  unfold higgsHopping
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun e _ => YangMills.Controls.trace_bound g _).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_refl]

end Coelestis.QuantumFieldTheory
