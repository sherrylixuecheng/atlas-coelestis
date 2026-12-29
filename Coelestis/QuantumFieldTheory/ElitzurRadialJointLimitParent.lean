import Coelestis.QuantumFieldTheory.ElitzurRadialSiteSourceAllFieldsParent

/-!
# QF-29 · Joint large-volume and zero-source limits for the radial site source

Weighted local variation controls unbounded observables directly under the
finite Gibbs law. With uniform quadratic radial moments this gives a linear
source bound for the bare Higgs observable. The same periodic laws admit
all-site invariant bare-field accumulation along joint sequences of increasing
side lengths and vanishing source strengths.
QF-29.32–35. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

open private abs_exp_sub_le_add_mul integral_tilted_div from
  Coelestis.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent

/-- Weighted Haar cancellation under an exponential tilt. Both envelopes
may be unbounded, with integrability imposed under the tilted law. -/
theorem haar_gauge_source_weighted_variation_bound {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSpace Ω] (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : G → Ω → Ω) (L A B D : Ω → ℝ)
    (hT : Measurable (fun z : G × Ω => T z.1 z.2))
    (hInv : ∀ b, MeasurePreserving (T b) μ μ) (hA : Measurable A)
    (hBound : ∀ p, |A p| ≤ B p) (hCent : ∀ p, (∫ b, A (T b p) ∂ν) = 0)
    (hBinv : ∀ b p, B (T b p) = B p)
    (hDinv : ∀ b p, D (T b p) = D p)
    (hVar : ∀ b p, |L (T b p) - L p| ≤ D p)
    (hW : Integrable (fun p => Real.exp (L p)) μ)
    (hB : Integrable B (μ.tilted L)) (hBD : Integrable (fun p => B p * D p) (μ.tilted L)) :
    |∫ p, A p ∂(μ.tilted L)| ≤ 2 * (∫ p, B p * D p ∂(μ.tilted L)) := by
  let w := fun p => Real.exp (L p)
  let P := ν.prod μ
  let R : G × Ω → Ω := fun z => T z.1 z.2
  have hSkew : MeasurePreserving (fun z : G × Ω => (z.1, R z)) P P :=
    (MeasurePreserving.id ν).skew_product hT (Eventually.of_forall fun b => (hInv b).map_eq)
  have hR : MeasurePreserving R P μ := (measurePreserving_snd (μ := ν) (ν := μ)).comp hSkew
  have hS : MeasurePreserving (Prod.snd : G × Ω → Ω) P μ := measurePreserving_snd
  let J := fun p => B p * D p
  have hWB : Integrable (fun p => w p * B p) μ :=
    (integrable_tilted_iff hW B).mp hB |>.congr
      (Eventually.of_forall fun p => smul_eq_mul _ _)
  have hWA : Integrable (fun p => w p * A p) μ := by
    apply hWB.mono' (hW.aestronglyMeasurable.mul hA.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change |w p * A p| ≤ w p * B p
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hBound p) (Real.exp_pos _).le
  have hWJ : Integrable (fun p => w p * J p) μ :=
    (integrable_tilted_iff hW J).mp hBD |>.congr
      (Eventually.of_forall fun p => smul_eq_mul _ _)
  have hCr : Integrable (fun z : G × Ω => w z.2 * A (R z)) P := by
    apply (hS.integrable_comp_of_integrable hWB).mono'
      ((hS.integrable_comp_of_integrable hW).aestronglyMeasurable.mul
        (hA.comp hT).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change |w z.2 * A (R z)| ≤ w z.2 * B z.2
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((hBound _).trans_eq (hBinv z.1 z.2)) (Real.exp_pos _).le
  have hZero : (∫ z : G × Ω, w z.2 * A (R z) ∂P) = 0 := by
    rw [integral_prod_symm _ hCr]
    simp_rw [integral_const_mul, R, hCent, mul_zero, integral_zero]
  have hChange : (∫ z : G × Ω, w (R z) * A (R z) ∂P) = ∫ p, w p * A p ∂μ := by
    have hF : Integrable (fun p => w p * A p) (P.map R) := by rwa [hR.map_eq]
    rw [← integral_map hR.measurable.aemeasurable hF.aestronglyMeasurable, hR.map_eq]
  have hDom (z : G × Ω) :
      |w (R z) * A (R z) - w z.2 * A (R z)| ≤
        (w (R z) * J (R z) + w z.2 * J z.2) := by
    rw [← sub_mul, abs_mul]
    have hΔ := (abs_exp_sub_le_add_mul (L (R z)) (L z.2)).trans
      (mul_le_mul_of_nonneg_right (hVar z.1 z.2) (by positivity))
    change |w (R z) - w z.2| ≤ D z.2 * (w (R z) + w z.2) at hΔ
    calc
      _ ≤ (D z.2 * (w (R z) + w z.2)) * B (R z) :=
        mul_le_mul hΔ (hBound _) (abs_nonneg _) (by
          exact mul_nonneg ((abs_nonneg _).trans (hVar z.1 z.2)) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = _ := by
        dsimp only [J]
        rw [show B (R z) = B z.2 from hBinv _ _, show D (R z) = D z.2 from hDinv _ _]
        ring
  have hPull (f : G × Ω → Ω) (hf : MeasurePreserving f P μ) :
      (∫ z, w (f z) * J (f z) ∂P) = ∫ p, w p * J p ∂μ := by
    have hF : Integrable (fun p => w p * J p) (P.map f) := by rwa [hf.map_eq]
    rw [← integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable, hf.map_eq]
  have hRA : Integrable (fun z : G × Ω => w (R z) * A (R z)) P :=
    hR.integrable_comp_of_integrable hWA
  have hRD : Integrable (fun z : G × Ω => w (R z) * J (R z)) P :=
    hR.integrable_comp_of_integrable hWJ
  have hSD : Integrable (fun z : G × Ω => w z.2 * J z.2) P :=
    hS.integrable_comp_of_integrable hWJ
  have hN : |∫ p, w p * A p ∂μ| ≤ 2 * (∫ p, w p * J p ∂μ) := by
    have hDiff := hRA.sub hCr
    rw [← hChange, ← sub_zero (∫ z : G × Ω, w (R z) * A (R z) ∂P), ← hZero,
      ← integral_sub hRA hCr]
    calc
      _ ≤ ∫ z : G × Ω, |w (R z) * A (R z) - w z.2 * A (R z)| ∂P :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : G × Ω, (w (R z) * J (R z) + w z.2 * J z.2) ∂P :=
        integral_mono hDiff.abs
          (hRD.add hSD)
          hDom
      _ = _ := by
        rw [integral_add hRD hSD, hPull R hR, hPull Prod.snd hS]
        ring
  have hZ := integral_exp_pos hW
  change |∫ p, A p ∂(μ.tilted L)| ≤ 2 * (∫ p, J p ∂(μ.tilted L))
  rw [integral_tilted_div μ L A, integral_tilted_div μ L J, abs_div, abs_of_pos hZ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hN hZ.le

open private hirm_transform_measurable from Coelestis.QuantumFieldTheory.HiggsElitzurRadialMode

/-- The untruncated bare Higgs order parameter obeys a linear finite-volume
source bound for all periodic side lengths. -/
theorem radial_higgs_unbounded_source_order_parameter_bound {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      ∀ x : RadialHiggsLatticeSite,
        |∫ p, radialHiggsBareOrderParameter ν x Q (radialHiggsBarePeriodic p)
          ∂(radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam)| ≤
          4 * |h| * ‖P‖ * ‖Q - BoundedContinuousFunction.const _ (∫ b, Q b ∂ν)‖ * C := by
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_second_moment ν τ P B H K U a ha
  obtain ⟨N, hN⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  refine ⟨C, ?_⟩
  intro l β h κ lam hβ hh hκ hLow hHigh x
  let v := radialHiggsPeriodicSite l x
  let priorLaw := higgsMatterMeasure (l := l) ν (radialHiggsMeasure ν τ)
  let L := fun p : RadialHiggsVolume g l =>
    -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p
  let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
  let T := higgsLocalTransform (g := g) (X := RadialHiggsValue g) v
  let Qc := Q - BoundedContinuousFunction.const _ (∫ b, Q b ∂ν)
  let A := fun p : RadialHiggsVolume g l => radius (p.2 v) * Qc (angular (p.2 v))
  let Bfun := fun p : RadialHiggsVolume g l => ‖Qc‖ * |radius (p.2 v)|
  let d := 2 * |h| * ‖P‖
  let Dfun := fun p : RadialHiggsVolume g l => d * |radius (p.2 v)|
  obtain ⟨hProb, hMom⟩ := hN l β h κ lam hβ hh hκ hLow hHigh
  have : IsProbabilityMeasure μ := hProb
  have hW : Integrable (fun p => Real.exp (L p)) priorLaw := by
    by_contra hn
    have hZero : μ = 0 := tilted_of_not_integrable hn
    exact (IsProbabilityMeasure.neZero μ).out hZero
  have hRadius (b : g.image) (p : RadialHiggsVolume g l) (x : Site l) :
      radius ((T b p).2 x) = radius (p.2 x) :=
    smul_radius (wilsonLocalRotation v b x) (p.2 x)
  have hVariation (b : g.image) (p : RadialHiggsVolume g l) :
      |L (T b p) - L p| ≤ Dfun p := by
    have hLink : (T b p).1 = wilsonLocalLinks v b p.1 := rfl
    have hSum :
        radialHiggsSiteSource P (T b p) - radialHiggsSiteSource P p =
          radius (p.2 v) * (P (angular ((T b p).2 v)) - P (angular (p.2 v))) := by
      unfold radialHiggsSiteSource
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single v]
      · rw [hRadius]
        ring
      · intro x _ hx
        have hOff : (T b p).2 x = p.2 x := by
          change wilsonLocalRotation v b x • p.2 x = _
          simp [wilsonLocalRotation, hx]
        rw [hOff, sub_self]
      · exact fun hv => (hv (Finset.mem_univ v)).elim
    have hProbe (q : RadialHiggsValue g) : |P (angular q)| ≤ ‖P‖ := by
      simpa only [Real.norm_eq_abs] using P.norm_coe_le_norm (angular q)
    have hOsc : |P (angular ((T b p).2 v)) - P (angular (p.2 v))| ≤ 2 * ‖P‖ :=
      (abs_sub _ _).trans (by linarith only [hProbe ((T b p).2 v), hProbe (p.2 v)])
    change |-β * wilsonEnergy (T b p).1 + radialHiggsAction κ lam (T b p) +
      h * radialHiggsSiteSource P (T b p) -
      (-β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p)| ≤ _
    rw [hLink, wilson_local_energy, radial_higgs_action_invariant κ lam v b p]
    rw [show -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P (T b p) -
      (-β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p) =
      h * (radialHiggsSiteSource P (T b p) - radialHiggsSiteSource P p) by ring, hSum, abs_mul, abs_mul]
    calc
      _ ≤ |h| * (|radius (p.2 v)| * (2 * ‖P‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOsc (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by dsimp [Dfun, d]; ring
  have hR : Measurable (fun p : RadialHiggsVolume g l => radius (p.2 v)) := measurable_radius.comp ((measurable_pi_apply v).comp measurable_snd)
  have hAm : Measurable A :=
    hR.mul (Qc.continuous.measurable.comp (measurable_angular.comp
      ((measurable_pi_apply v).comp measurable_snd)))
  have hAb (p : RadialHiggsVolume g l) : |A p| ≤ Bfun p := by
    change |radius (p.2 v) * Qc (angular (p.2 v))| ≤ ‖Qc‖ * |radius (p.2 v)|
    rw [abs_mul, mul_comm ‖Qc‖]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs] using Qc.norm_coe_le_norm (angular (p.2 v))) (abs_nonneg _)
  have hQC : (∫ b, Qc b ∂ν) = 0 := by
    change (∫ b, Q b - (∫ t, Q t ∂ν) ∂ν) = 0
    rw [integral_sub (BoundedContinuousFunction.integrable ν Q) (integrable_const _)]
    simp
  have hCent (p : RadialHiggsVolume g l) : (∫ b, A (T b p) ∂ν) = 0 := by
    have hAct (b : g.image) : A (T b p) = radius (p.2 v) * Qc (b * angular (p.2 v)) := by
      change radius (wilsonLocalRotation v b v • p.2 v) *
          Qc (angular (wilsonLocalRotation v b v • p.2 v)) = _
      simp [smul_radius, smul_angular, wilsonLocalRotation]
    simp_rw [hAct]
    rw [integral_const_mul, integral_mul_right_eq_self (μ := ν) (fun b => Qc b), hQC, mul_zero]
  have hR2 := hC l β h κ lam hβ hh hκ hLow hHigh v
  have hRint : Integrable (fun p : RadialHiggsVolume g l => radius (p.2 v) ^ 2) μ := by
    refine ⟨(hR.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hR2.trans_lt ENNReal.coe_lt_top
  have hRmean : (∫ p : RadialHiggsVolume g l, radius (p.2 v) ^ 2 ∂μ) ≤ (C : ℝ) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C),
      ofReal_integral_eq_lintegral_ofReal hRint (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.ofReal_coe_nnreal]
    exact hR2
  have hBD (p : RadialHiggsVolume g l) : Bfun p * Dfun p = (‖Qc‖ * d) * radius (p.2 v) ^ 2 := by
    simp only [Bfun, Dfun, ← sq_abs (radius (p.2 v))]
    ring
  have hBint : Integrable Bfun (priorLaw.tilted L) := (hMom v).1.const_mul _
  have hBDint : Integrable (fun p => Bfun p * Dfun p) (priorLaw.tilted L) :=
    (hRint.const_mul (‖Qc‖ * d)).congr (Eventually.of_forall fun p => (hBD p).symm)
  have hEstimate := haar_gauge_source_weighted_variation_bound ν priorLaw T L A Bfun Dfun
    (hirm_transform_measurable v)
    (higgs_local_measurePreserving v ν (radialHiggsMeasure ν τ)
      (radialHiggs_measurePreserving ν τ)) hAm hAb hCent
    (fun b p => by change ‖Qc‖ * |radius ((T b p).2 v)| = _; rw [hRadius])
    (fun b p => by change d * |radius ((T b p).2 v)| = _; rw [hRadius])
    hVariation hW hBint hBDint
  change |∫ p, A p ∂μ| ≤ _
  refine hEstimate.trans ?_
  change 2 * (∫ p, Bfun p * Dfun p ∂μ) ≤ _
  simp_rw [hBD, integral_const_mul]
  calc
    _ ≤ 2 * ((‖Qc‖ * d) * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRmean (by dsimp [d]; positivity)) (by norm_num)
    _ = _ := by dsimp [d, Qc]; ring

open private AngleWindowSpace allAnglesLift_measurable allAnglesRotation_continuous
  angleWindow_continuous windowRotation windowRotation_continuous windowRotation_mul
  windowRotation_commutes ext_of_angle_windows from
  Coelestis.QuantumFieldTheory.ElitzurRadialAllSitesParent
open private bareGauge_joint_continuous from Coelestis.QuantumFieldTheory.ElitzurRadialBareFieldParent

private theorem all_angles_joint_site_source_invariant {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g),
      (∀ n, (laws n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
          radialHiggsAllAnglesLift) ∧
      IsCompact (closure (range laws)) ∧
      ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
        Tendsto (laws ∘ ψ) atTop (𝓝 ω₀) →
        ∀ (x : RadialHiggsLatticeSite) (b : g.image),
          MeasurePreserving (radialHiggsAllAnglesRotation x b)
            (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) := by
  let Kraw := (RadialHiggsLatticeSite → g.image) × (ℕ → g.image)
  let : MetricSpace Kraw := TopologicalSpace.metrizableSpaceMetric Kraw
  let Ω := RadialHiggsAllAnglesSpace g
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  obtain ⟨D, hD⟩ := radial_higgs_unbounded_site_source_elitzur ν τ P B H K U a ha
  let finite (n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)
  have hFin (n : ℕ) := hC (L n) (β n) (h n) (κ n) (lam n)
    (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2
  let law (n : ℕ) : Measure Ω := (finite n).map radialHiggsAllAnglesLift
  let laws (n : ℕ) : ProbabilityMeasure Ω :=
    ⟨law n, (Measure.isProbabilityMeasure_map_iff allAnglesLift_measurable.aemeasurable).mpr
      (hFin n).1⟩
  have hRad (n k : ℕ) :
      (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂(laws n : Measure Ω)) ≤ C := by
    let site := radialHiggsPeriodicSite (L n) ((Encodable.decode (α := RadialHiggsLatticeSite) k).getD 0)
    have hMnew : Measurable (fun z : Ω => ENNReal.ofReal |z.2 k|) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    change (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂((finite n).map radialHiggsAllAnglesLift)) ≤ C
    rw [lintegral_map hMnew allAnglesLift_measurable]
    change (∫⁻ p, ENNReal.ofReal |radius (p.2 site)| ∂finite n) ≤ C
    rw [← ofReal_integral_eq_lintegral_ofReal ((hFin n).2 site).1
      (Eventually.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hFin n).2 site).2
  have hCompact : IsCompact (closure (range laws)) :=
    elitzur_radial_moment_weak_compact (K := Kraw) laws (fun _ => C) hRad
  refine ⟨laws, fun _ => rfl, hCompact, ?_⟩
  intro ω₀ ψ hψ hLim x b
  let μ : Measure Ω := ω₀
  let R := radialHiggsAllAnglesRotation (g := g) x b
  have hR : Continuous R := allAnglesRotation_continuous x b
  refine ⟨hR.measurable, ?_⟩
  apply ext_of_angle_windows
  intro s
  let proj : C(Ω, (AngleWindowSpace g s)) := ⟨radialHiggsAngleWindow s, angleWindow_continuous s⟩
  have hProj : Measurable (radialHiggsAngleWindow (g := g) s) := (angleWindow_continuous s).measurable
  rw [Measure.map_map hProj hR.measurable]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  let Rb : C((AngleWindowSpace g s), (AngleWindowSpace g s)) := ⟨windowRotation s x b, windowRotation_continuous s x b⟩
  let F' := F.compContinuous Rb - F
  let A : Ω →ᵇ ℝ := F'.compContinuous proj
  have hCent (p : (AngleWindowSpace g s)) : (∫ t, F' (windowRotation s x t p) ∂ν) = 0 := by
    let f : C(g.image, (AngleWindowSpace g s)) :=
      ⟨fun t => windowRotation s x t p, by
        apply Continuous.prodMk ?_ continuous_const
        apply continuous_pi fun y => ?_
        by_cases hy : (y : RadialHiggsLatticeSite) = x
        · simp only [ite_eq_left hy]
          exact continuous_id.mul (continuous_const : Continuous (fun _ : g.image => p.1 y))
        · simpa only [windowRotation, ite_eq_right hy] using
            (continuous_const : Continuous (fun _ : g.image => p.1 y))⟩
    have h1 : Integrable (fun t => F (windowRotation s x b (windowRotation s x t p))) ν :=
      BoundedContinuousFunction.integrable ν (F.compContinuous (Rb.comp f))
    have h2 : Integrable (fun t => F (windowRotation s x t p)) ν :=
      BoundedContinuousFunction.integrable ν (F.compContinuous f)
    change (∫ t, F (windowRotation s x b (windowRotation s x t p)) -
      F (windowRotation s x t p) ∂ν) = 0
    rw [integral_sub h1 h2]
    simp only [windowRotation_mul]
    have hEq := integral_mul_left_eq_self (μ := ν) (fun t => F (windowRotation s x t p)) b
    rw [hEq, sub_self]
  have hFinite : ∀ᶠ n in atTop,
      |∫ z, A z ∂(laws n : Measure Ω)| ≤ 4 * ‖A‖ * |h n| * ‖P‖ * D := by
    filter_upwards [radial_higgs_angle_window_eventually_equivariant (g := g)
      L hVolume x s] with n hn
    change |∫ z, A z ∂((finite n).map radialHiggsAllAnglesLift)| ≤ _
    rw [integral_map allAnglesLift_measurable.aemeasurable A.continuous.aestronglyMeasurable]
    apply hD (L n) (β n) (h n) (κ n) (lam n)
      (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2
      (radialHiggsPeriodicSite (L n) x) (A ∘ radialHiggsAllAnglesLift) ‖A‖
    · exact A.continuous.measurable.comp allAnglesLift_measurable
    · intro p
      simpa only [Function.comp_apply, Real.norm_eq_abs] using A.norm_coe_le_norm (radialHiggsAllAnglesLift p)
    · intro p
      have heq (t : g.image) : (A ∘ radialHiggsAllAnglesLift)
          (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) t p) =
            F' (windowRotation s x t (proj (radialHiggsAllAnglesLift p))) := by
        change F' (radialHiggsAngleWindow s
          (radialHiggsAllAnglesLift (higgsLocalTransform (radialHiggsPeriodicSite (L n) x) t p))) =
            F' (windowRotation s x t (radialHiggsAngleWindow s (radialHiggsAllAnglesLift p)))
        rw [hn t p, windowRotation_commutes]
      simp_rw [heq]
      exact hCent _
  have hSmall : Tendsto (fun n => 4 * ‖A‖ * |h n| * ‖P‖ * (D : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_mul] using
      (((hSource.abs.const_mul (4 * ‖A‖)).mul_const ‖P‖).mul_const (D : ℝ))
  have hVanishing : Tendsto (fun n => ∫ z, A z ∂(laws n : Measure Ω)) atTop (𝓝 0) :=
    squeeze_zero_norm' (hFinite.mono fun n hn => by simpa only [Real.norm_eq_abs] using hn) hSmall
  have hZero : (∫ z, A z ∂μ) = 0 :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLim A)
      (hVanishing.comp hψ.tendsto_atTop)
  let AF := F.compContinuous (proj.comp (⟨R, hR⟩ : C(Ω, Ω)))
  let BF := F.compContinuous proj
  have hDiff : (∫ z, AF z - BF z ∂μ) = 0 := by
    calc
      _ = ∫ z, A z ∂μ := by congr 1
      _ = 0 := hZero
  have hEq := sub_eq_zero.mp ((integral_sub (BoundedContinuousFunction.integrable μ AF)
    (BoundedContinuousFunction.integrable μ BF)).symm.trans hDiff)
  rw [integral_map (hProj.comp hR.measurable).aemeasurable F.continuous.aestronglyMeasurable,
    integral_map hProj.aemeasurable F.continuous.aestronglyMeasurable]
  exact hEq

/-- Along any joint sequence of increasing periodic side lengths and vanishing
source strengths, the exact bare-field laws have weak accumulations. Every
bare weak subsequential limit is gauge invariant and obeys local Haar
cancellation. A shared all-angle and bare subsequence is available. -/
theorem radial_higgs_unbounded_source_joint_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ n, (laws n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
          radialHiggsAllAnglesLift) ∧
      (∀ n, (push (laws n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
          radialHiggsBarePeriodic) ∧
      (∃ (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ),
        StrictMono φ ∧ Tendsto (laws ∘ φ) atTop (𝓝 ω) ∧
        Tendsto (fun n => push (laws (φ n))) atTop (𝓝 (push ω))) ∧
      (∀ (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (laws ∘ φ) atTop (𝓝 ω) →
        ∀ (x : RadialHiggsLatticeSite) (b : g.image),
          MeasurePreserving (radialHiggsAllAnglesRotation x b)
            (ω : Measure (RadialHiggsAllAnglesSpace g)) (ω : Measure (RadialHiggsAllAnglesSpace g))) ∧
      ∀ (σ : ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun n => push (laws (φ n))) atTop (𝓝 σ) →
        let μ := (σ : Measure (RadialHiggsBareSpace g))
        (∀ b : RadialHiggsLatticeSite → g.image, MeasurePreserving (radialHiggsBareGauge b) μ μ) ∧
        ∀ (x : RadialHiggsLatticeSite) (F : RadialHiggsBareSpace g → ℝ), Integrable F μ →
          (∀ᵐ p ∂μ, (∫ b, F (radialHiggsBareGauge (radialHiggsSiteField x b) p) ∂ν) = 0) →
          (∫ p, F p ∂μ) = 0 := by
  have hC := (radial_higgs_bare_reconstruction (g := g)).1
  let push := fun ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) =>
    ω.map radialHiggsBareReconstruct
  have hPush : Continuous push := ProbabilityMeasure.continuous_map hC
  obtain ⟨laws, hLaw, hCompact, hAll⟩ :=
    all_angles_joint_site_source_invariant ν τ P L β κ lam h hVolume hSource
      B K U a ha hBeta hKappa hLam
  have hMem (n : ℕ) : laws n ∈ closure (range laws) := subset_closure (mem_range_self n)
  refine ⟨laws, push, fun _ => rfl, hLaw, ?_, ?_, hAll, ?_⟩
  · intro n
    change ((laws n : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) = _
    rw [hLaw, Measure.map_map hC.measurable allAnglesLift_measurable]
    congr 1
    exact funext ((radial_higgs_bare_reconstruction (g := g)).2 (L n))
  · obtain ⟨ω, _, φ, hφ, hLim⟩ := hCompact.tendsto_subseq hMem
    exact ⟨ω, φ, hφ, hLim, (hPush.tendsto ω).comp hLim⟩
  · intro σ φ hφ hBare
    obtain ⟨ω, _, χ, hχ, hLim⟩ := hCompact.tendsto_subseq (fun n => hMem (φ n))
    have hSub : StrictMono (φ ∘ χ) := hφ.comp hχ
    have hLift : Tendsto (laws ∘ (φ ∘ χ)) atTop (𝓝 ω) := hLim
    have hSame : push ω = σ := tendsto_nhds_unique ((hPush.tendsto ω).comp hLift)
      (hBare.comp hχ.tendsto_atTop)
    rw [← hSame]
    let μ := (push ω : Measure (RadialHiggsBareSpace g))
    have hInv (b : RadialHiggsLatticeSite → g.image) :
        MeasurePreserving (radialHiggsBareGauge b) μ μ := by
      have hR : Measurable (radialHiggsBareGauge b) :=
        (bareGauge_joint_continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hD := radial_higgs_gauge_field_invariant (g := g)
        (ω : Measure (RadialHiggsAllAnglesSpace g)) (hAll ω (φ ∘ χ) hSub hLift) b
      refine ⟨hR, ?_⟩
      change ((ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct).map
        (radialHiggsBareGauge b) = (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct
      have hComm : radialHiggsBareGauge b ∘ radialHiggsBareReconstruct =
          radialHiggsBareReconstruct ∘ radialHiggsGaugeFieldRotation b :=
        (funext (radial_higgs_bare_reconstruction_equivariant b)).symm
      rw [Measure.map_map hR hC.measurable, hComm, ← Measure.map_map hC.measurable hD.measurable,
        hD.map_eq]
    refine ⟨hInv, ?_⟩
    intro x F hF hCent
    exact (radial_higgs_bare_haar_projection ν μ x (fun b => hInv (radialHiggsSiteField x b)) F hF).trans
      (integral_eq_zero_of_ae hCent)

/-- The true finite-volume bare Higgs expectations tend to zero along a joint
sequence, and every weak accumulation retains the integrable expectation. -/
theorem radial_higgs_unbounded_source_joint_order_parameter {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (x : RadialHiggsLatticeSite) (L : ℕ → ℕ+)
    (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (laws : ℕ → ProbabilityMeasure (RadialHiggsBareSpace g))
    (hLaw : ∀ n, (laws n : Measure (RadialHiggsBareSpace g)) =
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)).map
        radialHiggsBarePeriodic) :
    let F := radialHiggsBareOrderParameter ν x Q
    Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p)
        ∂(radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n))) atTop (𝓝 0) ∧
    ∀ (σ : ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (laws ∘ φ) atTop (𝓝 σ) →
      Integrable F (σ : Measure (RadialHiggsBareSpace g)) ∧
      (∫ p, F p ∂(σ : Measure (RadialHiggsBareSpace g))) = 0 := by
  let Ω := RadialHiggsBareSpace g
  let Qc : g.image →ᵇ ℝ := Q - BoundedContinuousFunction.const _ (∫ b, Q b ∂ν)
  let F := radialHiggsBareOrderParameter ν x Q
  have hFC : Continuous F := by
    have hEval : Continuous (fun p : Ω => p.2 x) := (continuous_apply x).comp continuous_snd
    exact hEval.snd.mul (Qc.continuous.comp hEval.fst)
  have hPer {l : ℕ+} : Measurable (radialHiggsBarePeriodic (g := g) (l := l)) := by
    rw [show radialHiggsBarePeriodic (g := g) (l := l) =
      radialHiggsBareReconstruct ∘ radialHiggsAllAnglesLift from
      (funext ((radial_higgs_bare_reconstruction (g := g)).2 l)).symm]
    exact (radial_higgs_bare_reconstruction (g := g)).1.measurable.comp allAnglesLift_measurable
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_second_moment ν τ P B H K U a ha
  obtain ⟨D, hD⟩ := radial_higgs_unbounded_source_order_parameter_bound ν τ P Q B H K U a ha
  let finite (n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h n) (κ n) (lam n)
  let v (n : ℕ) := radialHiggsPeriodicSite (L n) x
  have hR2 (n : ℕ) : (∫⁻ p, ENNReal.ofReal (radius (p.2 (v n)) ^ 2) ∂finite n) ≤ C :=
    hC (L n) (β n) (h n) (κ n) (lam n) (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2 (v n)
  let Q2 : ℝ≥0 := ⟨‖Qc‖ ^ 2, by positivity⟩
  let E := Q2 * C
  have hAQ (y : g.image) : |Qc y| ≤ ‖Qc‖ := by
    simpa only [Real.norm_eq_abs] using Qc.norm_coe_le_norm y
  have hSquare (n : ℕ) : (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(laws n : Measure Ω)) ≤ E := by
    have hFm : Measurable (fun p : Ω => ENNReal.ofReal (F p ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hFC.pow 2).measurable
    rw [hLaw, lintegral_map hFm hPer]
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (‖Qc‖ ^ 2 * radius (p.2 (v n)) ^ 2) ∂finite n := by
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        change (radius (p.2 (v n)) * Qc (angular (p.2 (v n)))) ^ 2 ≤ _
        rw [mul_pow, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs (Qc _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hAQ _) 2
      _ ≤ E := by
        have hRm : Measurable (fun p : RadialHiggsVolume g (L n) =>
            ENNReal.ofReal (radius (p.2 (v n)) ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((measurable_radius.comp ((measurable_pi_apply (v n)).comp measurable_snd)).pow_const 2)
        simp_rw [ENNReal.ofReal_mul (sq_nonneg ‖Qc‖)]
        rw [lintegral_const_mul _ hRm]
        have hE : (E : ℝ≥0∞) = ENNReal.ofReal (‖Qc‖ ^ 2) * (C : ℝ≥0∞) := by
          change ((Q2 * C : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Q2 : ℝ) * (C : ℝ≥0∞)
          rw [ENNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
        rw [hE]
        exact mul_le_mul' le_rfl (hR2 n)
  have hOrder (n : ℕ) : |∫ p, F (radialHiggsBarePeriodic p) ∂finite n| ≤
      4 * |h n| * ‖P‖ * ‖Qc‖ * D :=
    hD (L n) (β n) (h n) (κ n) (lam n)
      (hBeta n) (hH n) (hKappa n) (hLam n).1 (hLam n).2 x
  have hControl : Tendsto (fun n => 4 * |h n| * ‖P‖ * ‖Qc‖ * (D : ℝ)) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_mul] using
      ((((hSource.abs.const_mul 4).mul_const ‖P‖).mul_const ‖Qc‖).mul_const (D : ℝ))
  have hVanishing : Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p) ∂finite n) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hOrder n) hControl
  refine ⟨hVanishing, ?_⟩
  intro σ φ hφ hWeak
  obtain ⟨_, hInt, hConv⟩ := weak_expectation_tendsto_of_square_moment
    (laws ∘ φ) σ hWeak F hFC E (fun n => hSquare (φ n))
  have hMap (n : ℕ) : (∫ p, F p ∂(laws n : Measure Ω)) =
      ∫ p, F (radialHiggsBarePeriodic p) ∂finite n := by
    rw [hLaw, integral_map hPer.aemeasurable hFC.aestronglyMeasurable]
  refine ⟨hInt, tendsto_nhds_unique hConv ?_⟩
  change Tendsto (fun n => ∫ p, F p ∂(laws (φ n) : Measure Ω)) atTop (𝓝 0)
  simp_rw [hMap]
  exact hVanishing.comp hφ.tendsto_atTop

end Coelestis.QuantumFieldTheory
