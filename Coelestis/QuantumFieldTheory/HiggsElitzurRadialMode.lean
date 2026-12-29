import Coelestis.QuantumFieldTheory.WilsonElitzurExtensiveSource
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

/-- The local transformation is jointly measurable in the group element and the configuration
(proof-only copy of the private helper of `WilsonElitzurUniform`). -/
private theorem hirm_transform_measurable [MeasurableSpace X]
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
  exact measurable_fun_prod.2 ⟨hLinks, hMatter⟩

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
  let W (p : Configuration g l × (Site l → X)) :=
    Real.exp (-β * wilsonEnergy p.1 + H p + t * S p)
  let B : ℝ := Real.exp (|β| * (2 * Fintype.card (Site l × Directions)) + |t| * RS)
  have hE0 := (YangMills.Controls.wilsonEnergy_measurable g l).comp (measurable_fst :
    Measurable (Prod.fst : Configuration g l × (Site l → X) → Configuration g l))
  have hE : Measurable (fun p : Configuration g l × (Site l → X) => wilsonEnergy p.1) := by
    simpa only [Function.comp_def] using hE0
  have hWM : Measurable W := by
    have h := Real.measurable_exp.comp (((hE.const_mul (-β)).add hHm).add (hSm.const_mul t))
    simpa only [W, Pi.add_apply, Function.comp_def] using h
  have hWB (p : Configuration g l × (Site l → X)) : ‖W p‖ ≤ B * Real.exp (H p) := by
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < W p from Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hE := YangMills.Controls.wilsonEnergy_bound g l p.1
    have hE' : -β * wilsonEnergy p.1 ≤ |β| * (2 * Fintype.card (Site l × Directions)) := by
      calc -β * wilsonEnergy p.1 ≤ |-β * wilsonEnergy p.1| := le_abs_self _
           _ = |β| * |wilsonEnergy p.1| := by rw [abs_mul, abs_neg]
           _ ≤ _ := mul_le_mul_of_nonneg_left hE (abs_nonneg β)
    have hS' : t * S p ≤ |t| * RS := by
      calc t * S p ≤ |t * S p| := le_abs_self _
           _ = |t| * |S p| := abs_mul _ _
           _ ≤ _ := mul_le_mul_of_nonneg_left (hSb p) (abs_nonneg t)
    linarith
  have hW : Integrable W (higgsMatterMeasure ν ρ) :=
    Integrable.mono' (hHint.const_mul B) hWM.aestronglyMeasurable
      (Eventually.of_forall hWB)
  have hT := hirm_transform_measurable (X := X) (g := g) (l := l) v
  have hJ : Integrable (fun q : g.image × (Configuration g l × (Site l → X)) =>
      W (higgsLocalTransform v q.1 q.2) * A (higgsLocalTransform v q.1 q.2))
      (ν.prod (higgsMatterMeasure ν ρ)) := by
    have hJ0 := (hWM.mul hAm).comp hT
    have hJM : Measurable (fun q : g.image × (Configuration g l × (Site l → X)) =>
        W (higgsLocalTransform v q.1 q.2) * A (higgsLocalTransform v q.1 q.2)) := by
      simpa only [Pi.mul_apply, Function.comp_def] using hJ0
    have hG : Integrable (fun q : g.image × (Configuration g l × (Site l → X)) =>
        B * M * Real.exp (H q.2)) (ν.prod (higgsMatterMeasure ν ρ)) :=
      (hHint.const_mul (B * M)).comp_snd ν
    refine Integrable.mono' hG hJM.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [norm_mul, Real.norm_eq_abs (A _)]
    have h1 := hWB (higgsLocalTransform v q.1 q.2)
    rw [hGauge q.1 q.2] at h1
    calc ‖W (higgsLocalTransform v q.1 q.2)‖ * |A (higgsLocalTransform v q.1 q.2)|
        ≤ (B * Real.exp (H q.2)) * M :=
          mul_le_mul h1 (hAb _) (abs_nonneg _) (by positivity)
      _ = B * M * Real.exp (H q.2) := by ring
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
          simp [higgsLocalTransform, wilsonLocalLinks, wilsonLocalRotation]
        · funext x
          simp [higgsLocalTransform, matterLocalRotation, wilsonLocalRotation]
      mul_smul := higgs_local_mul v }
  have hInv (a : g.image) : MeasurePreserving (higgsLocalTransform (X := X) v a)
      (higgsMatterMeasure ν ρ) (higgsMatterMeasure ν ρ) :=
    higgs_local_measurePreserving v ν ρ hρ a
  unfold higgsSourcedExpectation
  refine haar_gauge_source_bound ν (higgsMatterMeasure ν ρ)
    (fun p => -β * wilsonEnergy p.1 + H p + t * S p) A M (|t| * K)
    hInv hW (integral_exp_pos hW) hJ hI havg hAb (by positivity) ?_
  intro a p
  change |-β * wilsonEnergy (higgsLocalTransform v a p).1 + H (higgsLocalTransform v a p) +
      t * S (higgsLocalTransform v a p) - (-β * wilsonEnergy p.1 + H p + t * S p)| ≤
    |t| * K
  have hfst : (higgsLocalTransform v a p).1 = wilsonLocalLinks v a p.1 := rfl
  rw [hfst, wilson_local_energy, hGauge a p,
    show -β * wilsonEnergy p.1 + H p + t * S (higgsLocalTransform v a p) -
        (-β * wilsonEnergy p.1 + H p + t * S p) =
        t * (S (higgsLocalTransform v a p) - S p) by ring,
    abs_mul]
  exact mul_le_mul_of_nonneg_left (hSloc a p) (abs_nonneg t)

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
  have hd : Tendsto (fun n => |t n| * K) atTop (𝓝 0) := by
    have ht' := continuous_abs.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using ht'.mul_const K
  exact haar_gauge_source_limit _ _ M hd fun n =>
    higgs_elitzur_integrable_matter_bound (v n) ν ρ hρ (β n) (t n) (H n) (S n) (A n) (RS n) K M
      (hHm n) (hSm n) (hAm n) (hGauge n) (hHint n) hK (hSb n) (hSloc n) (hAb n) (havg n)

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
  have key : ∀ r s φx φy u : g.image,
      (r * φx)⁻¹ * (r * u * s⁻¹) * (s * φy) = φx⁻¹ * u * φy := by
    intro r s φx φy u
    group
  unfold radialHiggsAction
  simp only [higgsLocalTransform, Prod.map_fst, Prod.map_snd, matterLocalRotation, smul_radius,
    smul_angular, wilsonLocalLinks, key]

/-- The radial Higgs action is measurable. -/
theorem measurable_radialHiggsAction (κ lam : ℝ) :
    Measurable (radialHiggsAction (g := g) (l := l) κ lam) := by
  have hFm : Measurable (fun q : g.image × g.image × g.image =>
      (q.1⁻¹ * q.2.1 * q.2.2).val.val.trace.re) := by
    have hm : Continuous (fun q : g.image × g.image × g.image => q.1⁻¹ * q.2.1 * q.2.2) :=
      (continuous_fst.inv.mul continuous_snd.fst).mul continuous_snd.snd
    have hv : Continuous (fun u : g.image =>
        ((u : UnitaryRepresentation g.n) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (Complex.continuous_re.comp (hv.comp hm).matrix_trace).measurable
  have hang (x : Site l) : Measurable
      (fun p : Configuration g l × (Site l → RadialHiggsValue g) => angular (p.2 x)) :=
    measurable_angular.comp ((measurable_pi_apply x).comp measurable_snd)
  have hrad (x : Site l) : Measurable
      (fun p : Configuration g l × (Site l → RadialHiggsValue g) => radius (p.2 x)) :=
    measurable_radius.comp ((measurable_pi_apply x).comp measurable_snd)
  have hlink (e : Site l × Axis) : Measurable
      (fun p : Configuration g l × (Site l → RadialHiggsValue g) => p.1 e) :=
    (measurable_pi_apply e).comp measurable_fst
  have hT (e : Site l × Axis) : Measurable
      (fun p : Configuration g l × (Site l → RadialHiggsValue g) =>
        ((angular (p.2 e.1))⁻¹ * p.1 e * angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re) := by
    have hP : Measurable (fun p : Configuration g l × (Site l → RadialHiggsValue g) =>
        ((angular (p.2 e.1), p.1 e, angular (p.2 (e.1 + Pi.single e.2 1))) :
          g.image × g.image × g.image)) :=
      (hang e.1).prodMk ((hlink e).prodMk (hang _))
    have h := hFm.comp hP
    exact h
  unfold radialHiggsAction
  refine (Measurable.const_mul ?_ κ).sub (Measurable.const_mul ?_ lam)
  · exact Finset.measurable_sum _ fun e _ => ((hrad e.1).mul (hrad _)).mul (hT e)
  · exact Finset.measurable_sum _ fun x _ => (((hrad x).pow_const 2).sub_const 1).pow_const 2

/-- For a positive quartic coupling the radial Higgs action is bounded above on each volume. -/
theorem radial_higgs_action_le (κ lam : ℝ) (hlam : 0 < lam)
    (p : Configuration g l × (Site l → RadialHiggsValue g)) :
    radialHiggsAction κ lam p ≤
      (Fintype.card (Site l) : ℝ) *
        (4 * |κ| * ((g.n + 1 : ℕ) : ℝ) + (4 * |κ| * ((g.n + 1 : ℕ) : ℝ)) ^ 2 / (4 * lam)) := by
  set d : ℝ := ((g.n + 1 : ℕ) : ℝ) with hd
  set a : ℝ := 4 * |κ| * d with ha
  set q : Site l → ℝ := fun x => radius (p.2 x) ^ 2 with hq
  have hd0 : 0 ≤ d := by positivity
  -- Each hopping term is at most `|κ| d (q_x + q_y) / 2`.
  have hterm (e : Site l × Axis) :
      κ * (radius (p.2 e.1) * radius (p.2 (e.1 + Pi.single e.2 1)) *
        ((angular (p.2 e.1))⁻¹ * p.1 e * angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re)
        ≤ |κ| * d * ((q e.1 + q (e.1 + Pi.single e.2 1)) / 2) := by
    set rx := radius (p.2 e.1)
    set ry := radius (p.2 (e.1 + Pi.single e.2 1))
    set T := ((angular (p.2 e.1))⁻¹ * p.1 e *
      angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re
    have hT : |T| ≤ d := YangMills.Controls.trace_bound g _
    have hxy : |rx| * |ry| ≤ (q e.1 + q (e.1 + Pi.single e.2 1)) / 2 := by
      have h2 := two_mul_le_add_sq |rx| |ry|
      simp only [hq, sq_abs] at h2 ⊢
      linarith
    calc κ * (rx * ry * T) ≤ |κ * (rx * ry * T)| := le_abs_self _
      _ = |κ| * (|rx| * |ry|) * |T| := by rw [abs_mul, abs_mul, abs_mul]; ring
      _ ≤ |κ| * ((q e.1 + q (e.1 + Pi.single e.2 1)) / 2) * d := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hxy (abs_nonneg κ)) hT (abs_nonneg _)
          exact mul_nonneg (abs_nonneg κ) (by positivity)
      _ = |κ| * d * ((q e.1 + q (e.1 + Pi.single e.2 1)) / 2) := by ring
  -- Translation reindexing of the link sum.
  have hshift : ∑ e : Site l × Axis, q (e.1 + Pi.single e.2 1) = ∑ e : Site l × Axis, q e.1 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1 : Site l)) _ _ (fun _ => rfl)
  have hcount : ∑ e : Site l × Axis, q e.1 = ∑ x : Site l, 4 * q x := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hhop : κ * ∑ e : Site l × Axis,
      radius (p.2 e.1) * radius (p.2 (e.1 + Pi.single e.2 1)) *
        ((angular (p.2 e.1))⁻¹ * p.1 e * angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re
      ≤ ∑ x : Site l, a * q x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun e _ => hterm e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hshift, hcount,
      ← Finset.mul_sum, ← Finset.mul_sum, ha]
    ring
  -- Completing the square at each site.
  have hsite (x : Site l) : a * q x - lam * (q x - 1) ^ 2 ≤ a + a ^ 2 / (4 * lam) := by
    have hsq : 0 ≤ lam * (q x - 1 - a / (2 * lam)) ^ 2 :=
      mul_nonneg hlam.le (sq_nonneg _)
    have hid : a * q x - lam * (q x - 1) ^ 2 =
        a + a ^ 2 / (4 * lam) - lam * (q x - 1 - a / (2 * lam)) ^ 2 := by
      field_simp
      ring
    linarith
  unfold radialHiggsAction
  have hpot : lam * ∑ x : Site l, (radius (p.2 x) ^ 2 - 1) ^ 2 =
      ∑ x : Site l, lam * (q x - 1) ^ 2 := by
    rw [Finset.mul_sum]
  rw [hpot]
  calc _ ≤ ∑ x : Site l, a * q x - ∑ x : Site l, lam * (q x - 1) ^ 2 := by linarith
    _ = ∑ x : Site l, (a * q x - lam * (q x - 1) ^ 2) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ _x : Site l, (a + a ^ 2 / (4 * lam)) := Finset.sum_le_sum fun x _ => hsite x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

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
  set C : ℝ := (Fintype.card (Site l) : ℝ) *
    (4 * |κ| * ((g.n + 1 : ℕ) : ℝ) + (4 * |κ| * ((g.n + 1 : ℕ) : ℝ)) ^ 2 / (4 * lam))
  have hHm := measurable_radialHiggsAction (g := g) (l := l) κ lam
  have hHint : Integrable
      (fun p : Configuration g l × (Site l → RadialHiggsValue g) =>
        Real.exp (radialHiggsAction κ lam p))
      (higgsMatterMeasure ν (radialHiggsMeasure ν τ)) := by
    refine Integrable.of_bound (Real.measurable_exp.comp hHm).aestronglyMeasurable
      (Real.exp C) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (radial_higgs_action_le κ lam hlam p)
  have hSm : Measurable (fun p : Configuration g l × (Site l → RadialHiggsValue g) =>
      wilsonLinkSource p.1) :=
    continuous_wilsonLinkSource.measurable.comp measurable_fst
  exact higgs_elitzur_integrable_matter_bound v ν (radialHiggsMeasure ν τ)
    (radialHiggs_measurePreserving ν τ) β h (radialHiggsAction κ lam)
    (fun p => wilsonLinkSource p.1) A
    ((Fintype.card (Site l × Axis) : ℝ) * ((g.n + 1 : ℕ) : ℝ)) (16 * ((g.n + 1 : ℕ) : ℝ)) M
    hHm hSm hAm (fun a p => radial_higgs_action_invariant κ lam v a p) hHint (by positivity)
    (fun p => wilson_link_source_bound p.1)
    (fun a p => wilson_link_source_local_variation v a p.1) hAb havg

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
  have hd : Tendsto (fun n => |h n| * (16 * ((g.n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hh' := continuous_abs.continuousAt.tendsto.comp hh
    simpa [Function.comp_def] using hh'.mul_const (16 * ((g.n + 1 : ℕ) : ℝ))
  exact haar_gauge_source_limit _ _ M hd fun n =>
    radial_higgs_elitzur_extensive_source_bound (v n) ν τ (β n) (h n) (κ n) (lam n) (hlam n)
      (A n) M (hAm n) (hAb n) (havg n)

end Coelestis.QuantumFieldTheory
