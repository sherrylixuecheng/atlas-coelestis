import Coelestis.QuantumFieldTheory.ElitzurRadialProductHaarParent

/-!
# QF-29 · Bare periodic Higgs and link fields in the ordered weak limit

The continuous reconstruction in integer-lattice coordinates undresses each
link, and recovers the original Higgs value as its angle and radius
(the model represents the matrix field by the pair whose value is radius
times angle). This reconstruction recovers actual periodic configurations
and intertwines lattice gauge fields. The same ordered weak selections
then give bare-field laws with Haar projection at each site.
QF-29.20–23. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A positively oriented integer-lattice link and its terminal site. -/
def radialHiggsLinkHead (e : RadialHiggsLatticeSite × Axis) : RadialHiggsLatticeSite :=
  e.1 + Pi.single e.2 1

/-- Bare links and original Higgs values on the integer lattice. -/
abbrev RadialHiggsBareSpace (g : GaugeGroup) :=
  ((RadialHiggsLatticeSite × Axis) → g.image) × (RadialHiggsLatticeSite → g.image × ℝ)

/-- Undress each link by its two endpoint angles, and recombine each Higgs pair. -/
noncomputable def radialHiggsBareReconstruct {g : GaugeGroup}
    (p : RadialHiggsAllAnglesSpace g) : RadialHiggsBareSpace g :=
  (fun e => p.1.1 e.1 * p.1.2 (Encodable.encode e) * (p.1.1 (radialHiggsLinkHead e))⁻¹,
    fun x => (p.1.1 x, p.2 (Encodable.encode x)))

/-- Periodic unfolding directly from the finite-volume bare fields. -/
def radialHiggsBarePeriodic {g : GaugeGroup} {l : ℕ+}
    (p : RadialHiggsVolume g l) : RadialHiggsBareSpace g :=
  (fun e => p.1 (radialHiggsPeriodicSite l e.1, e.2),
    fun x => p.2 (radialHiggsPeriodicSite l x))

/-- The usual lattice gauge transformation on bare links and Higgs values. -/
def radialHiggsBareGauge {g : GaugeGroup} (a : RadialHiggsLatticeSite → g.image)
    (p : RadialHiggsBareSpace g) : RadialHiggsBareSpace g :=
  (fun e => a e.1 * p.1 e * (a (radialHiggsLinkHead e))⁻¹,
    fun x => (a x * (p.2 x).1, (p.2 x).2))

/-- Gauge field supported at a single integer site. -/
noncomputable def radialHiggsSiteField {g : GaugeGroup} (x : RadialHiggsLatticeSite)
    (b : g.image) (y : RadialHiggsLatticeSite) : g.image :=
  if y = x then b else 1

/-- The continuous reconstruction agrees with periodic unfolding of the
original fields at every finite volume. -/
theorem radial_higgs_bare_reconstruction {g : GaugeGroup} :
    Continuous (radialHiggsBareReconstruct (g := g)) ∧
    ∀ (l : ℕ+) (p : RadialHiggsVolume g l),
      radialHiggsBareReconstruct (radialHiggsAllAnglesLift p) = radialHiggsBarePeriodic p := by
  constructor
  · apply Continuous.prodMk
    · refine continuous_pi fun e => ?_
      exact (((continuous_apply e.1).comp continuous_fst.fst).mul
        ((continuous_apply (Encodable.encode e)).comp continuous_fst.snd)).mul
          (((continuous_apply (radialHiggsLinkHead e)).comp continuous_fst.fst).inv)
    · refine continuous_pi fun x => ?_
      exact ((continuous_apply x).comp continuous_fst.fst).prodMk
        ((continuous_apply (Encodable.encode x)).comp continuous_snd)
  · intro l p
    have hHead (e : RadialHiggsLatticeSite × Axis) :
        radialHiggsPeriodicSite l (radialHiggsLinkHead e) =
          radialHiggsPeriodicSite l e.1 + Pi.single e.2 1 := by
      funext i
      change ((e.1 i + (Pi.single e.2 1 : RadialHiggsLatticeSite) i : ℤ) : ZMod l.val) =
        (e.1 i : ZMod l.val) + (Pi.single e.2 1 : Axis → ZMod l.val) i
      rw [Int.cast_add]
      congr 1
      by_cases hi : i = e.2 <;> simp [Pi.single_apply, hi]
    apply Prod.ext
    · funext e
      simp only [radialHiggsBareReconstruct, radialHiggsAllAnglesLift, radialHiggsLift,
        radialHiggsBarePeriodic, Encodable.encodek, Option.getD_some, hHead]
      group
    · funext x
      simp only [radialHiggsBareReconstruct, radialHiggsAllAnglesLift, radialHiggsLift,
        radialHiggsBarePeriodic, Encodable.encodek, Option.getD_some]
      rfl

/-- Under every lattice gauge field the reconstructed bare links and original
Higgs values transform by their respective endpoint and site rotations. -/
theorem radial_higgs_bare_reconstruction_equivariant {g : GaugeGroup}
    (a : RadialHiggsLatticeSite → g.image) (p : RadialHiggsAllAnglesSpace g) :
    radialHiggsBareReconstruct (radialHiggsGaugeFieldRotation a p) =
      radialHiggsBareGauge a (radialHiggsBareReconstruct p) := by
  apply Prod.ext
  · funext e
    change (a e.1 * p.1.1 e.1) * p.1.2 (Encodable.encode e) *
        (a (radialHiggsLinkHead e) * p.1.1 (radialHiggsLinkHead e))⁻¹ =
      a e.1 * (p.1.1 e.1 * p.1.2 (Encodable.encode e) * (p.1.1 (radialHiggsLinkHead e))⁻¹) *
        (a (radialHiggsLinkHead e))⁻¹
    group
  · rfl

private theorem bareGauge_joint_continuous {g : GaugeGroup} :
    Continuous (fun z : (RadialHiggsLatticeSite → g.image) × RadialHiggsBareSpace g =>
      radialHiggsBareGauge z.1 z.2) := by
  refine (continuous_pi fun e => ?_).prodMk (continuous_pi fun x => ?_)
  · exact (((continuous_apply e.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd.fst)).mul
        (((continuous_apply (radialHiggsLinkHead e)).comp continuous_fst).inv)
  · have h : Continuous (fun z : (RadialHiggsLatticeSite → g.image) × RadialHiggsBareSpace g =>
          z.2.2 x) := (continuous_apply x).comp continuous_snd.snd
    exact (((continuous_apply x).comp continuous_fst).mul h.fst).prodMk h.snd

private theorem siteField_continuous {g : GaugeGroup} (x : RadialHiggsLatticeSite) :
    Continuous (radialHiggsSiteField (g := g) x) := by
  refine continuous_pi fun y => ?_
  by_cases h : y = x
  · simp only [radialHiggsSiteField, ite_eq_left h]
    exact continuous_id
  · simpa only [radialHiggsSiteField, ite_eq_right h] using
      (continuous_const : Continuous (fun _ : g.image => (1 : g.image)))

private theorem allAnglesLift_measurable_for_bare {g : GaugeGroup} {l : ℕ+} :
    Measurable (radialHiggsAllAnglesLift (g := g) (l := l)) := by
  have hOld := (radial_higgs_lift_intertwines (g := g) (0 : Site l)).1
  have hA : Measurable (fun p : RadialHiggsVolume g l =>
      fun x => angular (p.2 (radialHiggsPeriodicSite l x))) :=
    measurable_pi_iff.mpr fun x => measurable_angular.comp
      ((measurable_pi_apply (radialHiggsPeriodicSite l x)).comp measurable_snd)
  exact (hA.prodMk (measurable_fst.snd.fst.comp hOld)).prodMk (measurable_snd.comp hOld)

/-- Single-site Haar averaging holds for every integrable real bare-field
probe of an invariant law, including Haar-centred local probes. -/
theorem radial_higgs_bare_haar_projection {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    (μ : Measure (RadialHiggsBareSpace g)) [IsProbabilityMeasure μ]
    (x : RadialHiggsLatticeSite)
    (hInv : ∀ b : g.image, MeasurePreserving
      (radialHiggsBareGauge (radialHiggsSiteField x b)) μ μ)
    (F : RadialHiggsBareSpace g → ℝ) (hF : Integrable F μ) :
    (∫ p, F p ∂μ) =
      (∫ p, ∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν ∂μ) := by
  let T : g.image × RadialHiggsBareSpace g → RadialHiggsBareSpace g :=
    fun z => radialHiggsBareGauge (radialHiggsSiteField x z.1) z.2
  have hPair : Continuous (fun z : g.image × RadialHiggsBareSpace g =>
      (radialHiggsSiteField x z.1, z.2)) :=
    ((siteField_continuous x).comp continuous_fst).prodMk continuous_snd
  have hT : Measurable T := ((bareGauge_joint_continuous (g := g)).comp hPair).measurable
  have hSkew : MeasurePreserving (fun z : g.image × RadialHiggsBareSpace g => (z.1, T z))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hT (Eventually.of_forall fun b => (hInv b).map_eq)
  have hAct : MeasurePreserving T (ν.prod μ) μ := (measurePreserving_snd (μ := ν) (ν := μ)).comp hSkew
  have hMap : Integrable F ((ν.prod μ).map T) := by rwa [hAct.map_eq]
  calc
    (∫ p, F p ∂μ) = ∫ z, F (T z) ∂ν.prod μ := by
      rw [← integral_map hT.aemeasurable hMap.aestronglyMeasurable, hAct.map_eq]
    _ = _ := integral_prod_symm _ (hAct.integrable_comp_of_integrable hF)

/-- The two ordered weak selections of the exact lifted periodic Gibbs laws
give the same selections of their periodic bare-field pushforwards. Each
resulting bare-field law is invariant under every lattice gauge field and
annihilates integrable probes with almost-everywhere zero local Haar average. -/
theorem radial_higgs_periodic_bare_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      (∀ j n, (push (laws j n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsGibbs (l := L n) ν τ (β n) (h j) (κ n) (lam n)).map radialHiggsBarePeriodic) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      (∀ (j : ℕ) (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ),
        Tendsto (laws j ∘ φ) atTop (𝓝 ω) →
        Tendsto (fun n => push (laws j (φ n))) atTop (𝓝 (push ω))) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          let μ := (push ω₀ : Measure (RadialHiggsBareSpace g))
          Tendsto (fun j => push (ω (ψ j))) atTop (𝓝 (push ω₀)) ∧
          (∀ b : RadialHiggsLatticeSite → g.image, MeasurePreserving (radialHiggsBareGauge b) μ μ) ∧
          ∀ (x : RadialHiggsLatticeSite) (F : RadialHiggsBareSpace g → ℝ),
            Integrable F μ →
            (∀ᵐ p ∂μ, (∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν) = 0) →
            (∫ p, F p ∂μ) = 0 := by
  have hC := (radial_higgs_bare_reconstruction (g := g)).1
  let push := fun ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) =>
    ω.map radialHiggsBareReconstruct
  have hPush : Continuous push := ProbabilityMeasure.continuous_map hC
  obtain ⟨laws, hLaws, hFixed, hOrdered⟩ :=
    radial_higgs_periodic_all_sites_invariant ν τ L β κ lam h hVolume hSource
      B K U a ha hBeta hKappa hLam
  refine ⟨laws, push, fun _ => rfl, hLaws, ?_, hFixed, ?_, ?_⟩
  · intro j n
    change ((laws j n : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) = _
    rw [hLaws, Measure.map_map hC.measurable allAnglesLift_measurable_for_bare]
    congr 1
    exact funext ((radial_higgs_bare_reconstruction (g := g)).2 (L n))
  · intro j ω φ hLim
    exact (hPush.tendsto ω).comp hLim
  · intro ω hω
    obtain ⟨hExists, hEvery⟩ := hOrdered ω hω
    refine ⟨hExists, ?_⟩
    intro ω₀ ψ hψ hLim
    let μ := (push ω₀ : Measure (RadialHiggsBareSpace g))
    have hInv (b : RadialHiggsLatticeSite → g.image) :
        MeasurePreserving (radialHiggsBareGauge b) μ μ := by
      have hR : Measurable (radialHiggsBareGauge b) :=
        (bareGauge_joint_continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hD := radial_higgs_gauge_field_invariant (g := g)
        (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (hEvery ω₀ ψ hψ hLim) b
      refine ⟨hR, ?_⟩
      change ((ω₀ : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct).map
        (radialHiggsBareGauge b) = (ω₀ : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct
      have hComm : radialHiggsBareGauge b ∘ radialHiggsBareReconstruct =
          radialHiggsBareReconstruct ∘ radialHiggsGaugeFieldRotation b :=
        (funext (radial_higgs_bare_reconstruction_equivariant b)).symm
      rw [Measure.map_map hR hC.measurable, hComm, ← Measure.map_map hC.measurable hD.measurable,
        hD.map_eq]
    refine ⟨(hPush.tendsto ω₀).comp hLim, hInv, ?_⟩
    intro x F hF hCent
    exact (radial_higgs_bare_haar_projection ν μ x (fun b => hInv (radialHiggsSiteField x b)) F hF).trans
      (integral_eq_zero_of_ae hCent)

end Coelestis.QuantumFieldTheory
