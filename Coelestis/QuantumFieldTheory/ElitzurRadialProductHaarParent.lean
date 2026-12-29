import Coelestis.QuantumFieldTheory.ElitzurRadialAllSitesParent
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# QF-29 · Gauge-field invariance and product Haar law of the retained angles

Single-site invariance of one all-angle radial Higgs law extends to every
lattice gauge field acting simultaneously. The original angles then have
product Haar law and are independent of the combined dressed-link and radial
coordinates. The measure identity yields Haar averaging for integrable
real probes. The assertion concerns these coordinates of the ordered weak
limits. It makes no claim of a DLR specification or of uniqueness of a limit.
QF-29.16–19. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure Set YangMills YangMills.Strong
open scoped Classical ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- Coordinates complementary to the original angle field. -/
abbrev RadialHiggsDressedRadial (g : GaugeGroup) := (ℕ → g.image) × (ℕ → ℝ)

/-- Reassociate the original angle field and its two complementary arrays. -/
noncomputable def radialHiggsAngleBlocks (g : GaugeGroup) :
    RadialHiggsAllAnglesSpace g ≃ᵐ (RadialHiggsLatticeSite → g.image) × RadialHiggsDressedRadial g :=
  MeasurableEquiv.prodAssoc

/-- Simultaneous gauge rotation in the original-angle and dressed-link coordinates. -/
def radialHiggsGaugeFieldRotation {g : GaugeGroup} (a : RadialHiggsLatticeSite → g.image)
    (p : RadialHiggsAllAnglesSpace g) : RadialHiggsAllAnglesSpace g :=
  ((a * p.1.1, p.1.2), p.2)

/-- On a single probability law, invariance at each site implies invariance
under an arbitrary lattice gauge field, including fields of infinite support. -/
theorem radial_higgs_gauge_field_invariant {g : GaugeGroup}
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ)
    (a : RadialHiggsLatticeSite → g.image) :
    MeasurePreserving (radialHiggsGaugeFieldRotation a) μ μ := by
  let rotate := radialHiggsGaugeFieldRotation (g := g)
  have hContinuous (b : RadialHiggsLatticeSite → g.image) : Continuous (rotate b) :=
    ((continuous_const.mul continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
  let cut (s : Finset RadialHiggsLatticeSite) (x : RadialHiggsLatticeSite) :=
    if x ∈ s then a x else 1
  have hCut (s : Finset RadialHiggsLatticeSite) : MeasurePreserving (rotate (cut s)) μ μ := by
    induction s using Finset.induction_on with
    | empty =>
      convert MeasurePreserving.id μ using 1
      funext p
      simp [rotate, radialHiggsGaugeFieldRotation, cut, show cut ∅ = 1 by
        funext x
        simp [cut]]
    | @insert x s hx ih =>
      have hEq : rotate (cut (insert x s)) =
          radialHiggsAllAnglesRotation x (a x) ∘ rotate (cut s) := by
        funext p
        apply Prod.ext
        · apply Prod.ext
          · funext y
            change cut (insert x s) y * p.1.1 y =
              if y = x then a x * (cut s y * p.1.1 y) else cut s y * p.1.1 y
            by_cases h : y = x
            · subst y
              simp [cut, hx]
            · simp [cut, h]
          · rfl
        · rfl
      rw [hEq]
      exact (hSite x (a x)).comp ih
  let S (n : ℕ) := (Finset.range n).image
    (fun k => (Encodable.decode (α := RadialHiggsLatticeSite) k).getD 0)
  have hMem (x : RadialHiggsLatticeSite) : ∀ᶠ n in atTop, x ∈ S n := by
    filter_upwards [eventually_ge_atTop (Encodable.encode x + 1)] with n hn
    refine Finset.mem_image.mpr ⟨Encodable.encode x, Finset.mem_range.mpr hn, ?_⟩
    simp
  have hLim (p : RadialHiggsAllAnglesSpace g) :
      Tendsto (fun n => rotate (cut (S n)) p) atTop (𝓝 (rotate a p)) := by
    refine Filter.Tendsto.prodMk_nhds (Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
      tendsto_const_nhds
    exact tendsto_pi_nhds.mpr fun x => tendsto_const_nhds.congr' <|
      (hMem x).mono fun n hn => by simp [cut, hn]
  refine ⟨(hContinuous a).measurable, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (hContinuous a).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  have hDom := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => ‖F‖)
    (fun n => (F.continuous.comp (hContinuous (cut (S n)))).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun p => F.norm_coe_le_norm _)
    (Eventually.of_forall fun p => (F.continuous.tendsto _).comp (hLim p))
  have hEq (n : ℕ) : (∫ p, F (rotate (cut (S n)) p) ∂μ) = ∫ p, F p ∂μ := by
    rw [← integral_map (hContinuous _).measurable.aemeasurable F.continuous.aestronglyMeasurable,
      (hCut (S n)).map_eq]
  simpa only [hEq] using tendsto_nhds_unique hDom
    (show Tendsto (fun n => ∫ p, F (rotate (cut (S n)) p) ∂μ) atTop (𝓝 (∫ p, F p ∂μ)) by
      simp only [hEq]
      exact tendsto_const_nhds)

/-- The product Haar factor concerns the undressed Higgs angles and the other
factor is the joint marginal of the dressed links and radii. -/
theorem radial_higgs_angle_product_haar {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ) :
    let joint := μ.map (radialHiggsAngleBlocks g)
    joint = (Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)).prod
      (joint.map Prod.snd) := by
  let A := RadialHiggsLatticeSite → g.image
  let D := RadialHiggsDressedRadial g
  let e := radialHiggsAngleBlocks g
  let joint := μ.map e
  let ρ := joint.map Prod.snd
  let H : Measure A := Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)
  have : IsMulLeftInvariant H := by
    constructor
    intro a
    change H.map (fun p x => a x * p x) = H
    rw [show H = Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν) from rfl,
      Measure.infinitePi_map_pi]
    · simp only [map_mul_left_eq_self]
    · exact fun x => measurable_const_mul (a x)
  have : IsHaarMeasure H :=
    isHaarMeasure_of_isCompact_nonempty_interior H univ isCompact_univ
      (by simp) (by simp) (by simp)
  have : IsFiniteMeasure joint := Measure.isFiniteMeasure_map μ e
  change joint = H.prod ρ
  apply Measure.ext_prod
  intro s t hs ht
  let slice : Measure A := (joint.restrict (Prod.snd ⁻¹' t)).map Prod.fst
  have hSlice (u : Set A) (hu : MeasurableSet u) : slice u = joint (u ×ˢ t) := by
    rw [show slice = (joint.restrict (Prod.snd ⁻¹' t)).map Prod.fst from rfl, Measure.map_apply measurable_fst hu,
      Measure.restrict_apply (measurable_fst hu)]
    rfl
  have : IsFiniteMeasure slice := Measure.isFiniteMeasure_map _ Prod.fst
  have : IsMulLeftInvariant slice := by
    constructor
    intro a
    let T : A × D → A × D := fun p => (a * p.1, p.2)
    have hT : Measurable T := ((measurable_const_mul a).comp measurable_fst).prodMk measurable_snd
    have hMap : joint.map T = joint := by
      rw [show joint = μ.map e from rfl, Measure.map_map hT e.measurable,
        show T ∘ e = e ∘ radialHiggsGaugeFieldRotation a from rfl,
        ← Measure.map_map e.measurable (radial_higgs_gauge_field_invariant μ hSite a).measurable,
        (radial_higgs_gauge_field_invariant μ hSite a).map_eq]
    ext u hu
    rw [Measure.map_apply (measurable_const_mul a) hu,
      hSlice _ ((measurable_const_mul a) hu), hSlice u hu]
    have hRect := congrArg (fun σ : Measure (A × D) => σ (u ×ˢ t)) hMap
    change joint.map T (u ×ˢ t) = joint (u ×ˢ t) at hRect
    rw [Measure.map_apply hT (hu.prod ht)] at hRect
    exact hRect
  have hScale := isMulInvariant_eq_smul_of_compactSpace slice H
  have hMass : slice univ = (haarScalarFactor slice H : ℝ≥0∞) := by
    conv_lhs => rw [hScale]
    simp
  have hMarg : slice univ = ρ t := by
    rw [hSlice univ MeasurableSet.univ, show ρ = joint.map Prod.snd from rfl,
      Measure.map_apply measurable_snd ht, univ_prod]
  rw [Measure.prod_prod, ← hSlice s hs, ← hMarg]
  conv_lhs => rw [hScale]
  simp only [smul_apply, ENNReal.smul_def, hMass]
  exact mul_comm _ _

/-- The exact Haar decomposition averages integrable probes over their angle
field. In particular, a probe centred almost everywhere in this field vanishes. -/
theorem radial_higgs_integrable_angle_haar {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (a : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x a) μ μ)
    (F : (RadialHiggsLatticeSite → g.image) × RadialHiggsDressedRadial g → ℝ)
    (hF : Integrable F (μ.map (radialHiggsAngleBlocks g))) :
    let joint := μ.map (radialHiggsAngleBlocks g)
    let ρ := joint.map Prod.snd
    let H := Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)
    (∫ p, F (radialHiggsAngleBlocks g p) ∂μ) = (∫ r, ∫ a, F (a, r) ∂H ∂ρ) ∧
    ((∀ᵐ r ∂ρ, (∫ a, F (a, r) ∂H) = 0) → (∫ p, F (radialHiggsAngleBlocks g p) ∂μ) = 0) := by
  let e := radialHiggsAngleBlocks g
  let joint := μ.map e
  let ρ := joint.map Prod.snd
  let H := Measure.infinitePi (fun _ : RadialHiggsLatticeSite => ν)
  have hEq : joint = H.prod ρ := radial_higgs_angle_product_haar ν μ hSite
  have hF' : Integrable F (H.prod ρ) := hEq ▸ hF
  change (∫ p, F (e p) ∂μ) = (∫ r, ∫ a, F (a, r) ∂H ∂ρ) ∧ _
  have hIntegral : (∫ p, F (e p) ∂μ) = ∫ r, ∫ a, F (a, r) ∂H ∂ρ := by
    rw [← integral_map e.measurable.aemeasurable hF.aestronglyMeasurable]
    change (∫ p, F p ∂joint) = _
    rw [hEq]
    exact integral_prod_symm F hF'
  exact ⟨hIntegral, fun hZero => hIntegral.trans (integral_eq_zero_of_ae hZero)⟩

/-- A complex integrable probe with a nontrivial gauge covariance multiplier
under any one lattice field rotation has zero expectation. -/
theorem radial_higgs_integrable_gauge_charge_vanishes {g : GaugeGroup}
    (μ : Measure (RadialHiggsAllAnglesSpace g)) [IsProbabilityMeasure μ]
    (hSite : ∀ (x : RadialHiggsLatticeSite) (b : g.image),
      MeasurePreserving (radialHiggsAllAnglesRotation x b) μ μ)
    (a : RadialHiggsLatticeSite → g.image) (c : ℂ) (hc : c ≠ 1)
    (F : RadialHiggsAllAnglesSpace g → ℂ) (hF : Integrable F μ)
    (hCov : ∀ᵐ p ∂μ, F (radialHiggsGaugeFieldRotation a p) = c * F p) :
    (∫ p, F p ∂μ) = 0 := by
  have hMP := radial_higgs_gauge_field_invariant μ hSite a
  have hMap : (∫ p, F (radialHiggsGaugeFieldRotation a p) ∂μ) = ∫ p, F p ∂μ := by
    have hFmap : Integrable F (μ.map (radialHiggsGaugeFieldRotation a)) := by
      rwa [hMP.map_eq]
    rw [← integral_map hMP.measurable.aemeasurable hFmap.aestronglyMeasurable, hMP.map_eq]
  have hMul := integral_congr_ae hCov
  rw [integral_const_mul, hMap] at hMul
  have hZero : (c - 1) * (∫ p, F p ∂μ) = 0 := by
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr hMul.symm
  exact (mul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hc)

end Coelestis.QuantumFieldTheory
