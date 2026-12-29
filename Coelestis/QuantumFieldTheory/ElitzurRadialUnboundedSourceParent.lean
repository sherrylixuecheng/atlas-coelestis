import Coelestis.QuantumFieldTheory.ElitzurRadialBareFieldParent

/-!
# QF-29 · An unbounded radial Higgs symmetry-breaking source

The local Gibbs estimate uses an integrable envelope for the log-weight
variation. In the radial model the source is the sum of radius times a
bounded angular probe over all sites. A positive quartic potential and
periodic translation yield a volume-uniform first moment, so the local
Haar-centred expectation vanishes as the source tends to zero.
QF-29.24–27. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

private theorem abs_exp_sub_le_add_mul (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm a b, abs_sub_comm (Real.exp a) (Real.exp b), add_comm (Real.exp a)]
    exact this b a (le_of_not_ge hab)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, show a + (b - a) = b by ring] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have hPos := mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos b).le
  nlinarith only [h, hPos]

private theorem integral_tilted_div {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L F : Ω → ℝ) :
    (∫ p, F p ∂(μ.tilted L)) =
      (∫ p, Real.exp (L p) * F p ∂μ) / (∫ p, Real.exp (L p) ∂μ) := by
  rw [integral_tilted, div_eq_mul_inv, ← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change ((Real.exp (L p) / _) • F p) = _
    rw [smul_eq_mul, div_eq_mul_inv]
    ring

/-- A locally invariant reference measure gives a tilted Haar cancellation
bound controlled by the Gibbs first moment of an invariant oscillation envelope. -/
theorem haar_gauge_source_first_moment_bound {G Ω : Type*} [MeasurableSpace G]
    [MeasurableSpace Ω] (ν : Measure G) [IsProbabilityMeasure ν] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : G → Ω → Ω) (L A D : Ω → ℝ) (M : ℝ)
    (hT : Measurable (fun z : G × Ω => T z.1 z.2))
    (hInv : ∀ b, MeasurePreserving (T b) μ μ) (hA : Measurable A)
    (hBound : ∀ p, |A p| ≤ M) (hCent : ∀ p, (∫ b, A (T b p) ∂ν) = 0)
    (hDpos : ∀ p, 0 ≤ D p) (hDinv : ∀ b p, D (T b p) = D p)
    (hVar : ∀ b p, |L (T b p) - L p| ≤ D p)
    (hW : Integrable (fun p => Real.exp (L p)) μ)
    (hMoment : Integrable D (μ.tilted L)) :
    |∫ p, A p ∂(μ.tilted L)| ≤ 2 * M * (∫ p, D p ∂(μ.tilted L)) := by
  let w := fun p => Real.exp (L p)
  let P := ν.prod μ
  let R : G × Ω → Ω := fun z => T z.1 z.2
  have hSkew : MeasurePreserving (fun z : G × Ω => (z.1, R z)) P P :=
    (MeasurePreserving.id ν).skew_product hT (Eventually.of_forall fun b => (hInv b).map_eq)
  have hR : MeasurePreserving R P μ := (measurePreserving_snd (μ := ν) (ν := μ)).comp hSkew
  have hS : MeasurePreserving (Prod.snd : G × Ω → Ω) P μ := measurePreserving_snd
  have hWA : Integrable (fun p => w p * A p) μ := by
    apply (hW.const_mul M).mono' (hW.aestronglyMeasurable.mul hA.aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change |w p * A p| ≤ M * w p
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hBound p) (Real.exp_pos _).le
  have hWD : Integrable (fun p => w p * D p) μ :=
    (integrable_tilted_iff hW D).mp hMoment |>.congr
      (Eventually.of_forall fun p => smul_eq_mul _ _)
  have hCr : Integrable (fun z : G × Ω => w z.2 * A (R z)) P := by
    apply (hS.integrable_comp_of_integrable (hW.const_mul M)).mono'
      ((hS.integrable_comp_of_integrable hW).aestronglyMeasurable.mul
        (hA.comp hT).aestronglyMeasurable)
    exact Eventually.of_forall fun z => by
      change |w z.2 * A (R z)| ≤ M * w z.2
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hBound _) (Real.exp_pos _).le
  have hZero : (∫ z : G × Ω, w z.2 * A (R z) ∂P) = 0 := by
    rw [integral_prod_symm _ hCr]
    simp_rw [integral_const_mul, R, hCent, mul_zero, integral_zero]
  have hChange : (∫ z : G × Ω, w (R z) * A (R z) ∂P) = ∫ p, w p * A p ∂μ := by
    have hF : Integrable (fun p => w p * A p) (P.map R) := by rwa [hR.map_eq]
    rw [← integral_map hR.measurable.aemeasurable hF.aestronglyMeasurable, hR.map_eq]
  have hDom (z : G × Ω) :
      |w (R z) * A (R z) - w z.2 * A (R z)| ≤
        M * (w (R z) * D (R z) + w z.2 * D z.2) := by
    rw [← sub_mul, abs_mul]
    have hΔ := (abs_exp_sub_le_add_mul (L (R z)) (L z.2)).trans
      (mul_le_mul_of_nonneg_right (hVar z.1 z.2) (by positivity))
    change |w (R z) - w z.2| ≤ D z.2 * (w (R z) + w z.2) at hΔ
    calc
      _ ≤ (D z.2 * (w (R z) + w z.2)) * M :=
        mul_le_mul hΔ (hBound _) (abs_nonneg _) (by
          exact mul_nonneg (hDpos _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = _ := by rw [show D (R z) = D z.2 from hDinv _ _]; ring
  have hPull (f : G × Ω → Ω) (hf : MeasurePreserving f P μ) :
      (∫ z, w (f z) * D (f z) ∂P) = ∫ p, w p * D p ∂μ := by
    have hF : Integrable (fun p => w p * D p) (P.map f) := by rwa [hf.map_eq]
    rw [← integral_map hf.measurable.aemeasurable hF.aestronglyMeasurable, hf.map_eq]
  have hRA : Integrable (fun z : G × Ω => w (R z) * A (R z)) P :=
    hR.integrable_comp_of_integrable hWA
  have hRD : Integrable (fun z : G × Ω => w (R z) * D (R z)) P :=
    hR.integrable_comp_of_integrable hWD
  have hSD : Integrable (fun z : G × Ω => w z.2 * D z.2) P :=
    hS.integrable_comp_of_integrable hWD
  have hN : |∫ p, w p * A p ∂μ| ≤ 2 * M * (∫ p, w p * D p ∂μ) := by
    have hDiff := hRA.sub hCr
    rw [← hChange, ← sub_zero (∫ z : G × Ω, w (R z) * A (R z) ∂P), ← hZero,
      ← integral_sub hRA hCr]
    calc
      _ ≤ ∫ z : G × Ω, |w (R z) * A (R z) - w z.2 * A (R z)| ∂P :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : G × Ω, M * (w (R z) * D (R z) + w z.2 * D z.2) ∂P :=
        integral_mono hDiff.abs
          ((hRD.add hSD).const_mul M)
          hDom
      _ = _ := by
        rw [integral_const_mul, integral_add hRD hSD, hPull R hR, hPull Prod.snd hS]
        ring
  have hZ := integral_exp_pos hW
  rw [integral_tilted_div μ L A, integral_tilted_div μ L D, abs_div, abs_of_pos hZ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hN hZ.le

/-- The same one-site coupling to a bounded angular probe is applied
at every site, with linear growth in the signed radius. -/
noncomputable def radialHiggsSiteSource {g : GaugeGroup} {l : ℕ+}
    (P : g.image →ᵇ ℝ) (p : RadialHiggsVolume g l) : ℝ :=
  ∑ x : Site l, radius (p.2 x) * P (angular (p.2 x))

/-- The radial Higgs Gibbs law with an extensive angular-radial source. -/
noncomputable def radialHiggsSiteSourcedGibbs {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) (τ : Measure ℝ) (P : g.image →ᵇ ℝ)
    (β h κ lam : ℝ) : Measure (RadialHiggsVolume g l) :=
  (higgsMatterMeasure ν (radialHiggsMeasure ν τ)).tilted
    (fun p => -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p)

-- These coercive background and translation ingredients are the audited
-- finite-volume routines used for the bounded-link source.
open private radiusSum gibbsLog gibbsLog_measurable hopTerm shiftVolume shift_matter
  shiftVolume_preserves gibbsLog_shift radialReference_box from
  Coelestis.QuantumFieldTheory.ElitzurRadialMomentParent

private theorem siteSource_measurable {g : GaugeGroup} {l : ℕ+} (P : g.image →ᵇ ℝ) :
    Measurable (radialHiggsSiteSource (l := l) P) :=
  Finset.measurable_sum _ fun x _ =>
    (measurable_radius.comp ((measurable_pi_apply x).comp measurable_snd)).mul
      (P.continuous.measurable.comp (measurable_angular.comp
        ((measurable_pi_apply x).comp measurable_snd)))

private theorem siteSource_abs_le {g : GaugeGroup} {l : ℕ+}
    (P : g.image →ᵇ ℝ) (p : RadialHiggsVolume g l) :
    |radialHiggsSiteSource P p| ≤ ‖P‖ * radiusSum p := by
  unfold radialHiggsSiteSource radiusSum
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [Real.norm_eq_abs] using P.norm_coe_le_norm (angular (p.2 x))) (abs_nonneg _)

private theorem siteSource_shift {g : GaugeGroup} {l : ℕ+} (P : g.image →ᵇ ℝ)
    (u : Site l) (p : RadialHiggsVolume g l) :
    radialHiggsSiteSource P (shiftVolume u p) = radialHiggsSiteSource P p := by
  unfold radialHiggsSiteSource
  exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun x => by simp [shift_matter])

set_option maxHeartbeats 1200000 in
/-- Even for arbitrary radial probability references, the extensive site source
preserves normalization and volume-uniform absolute first radial moments. -/
theorem radial_higgs_site_source_uniform_first_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
      IsProbabilityMeasure μ ∧ ∀ x : Site l,
        Integrable (fun p => |radius (p.2 x)|) μ ∧
        (∫ p, |radius (p.2 x)| ∂μ) ≤ C := by
  obtain ⟨R, hR⟩ := radialReference_box (τ := τ)
  let I : Set ℝ := Icc (-(R : ℝ)) (R : ℝ)
  let q := (τ I).toReal
  have hq : 0 < q := ENNReal.toReal_pos hR.ne' (measure_ne_top _ _)
  have hqOne : q ≤ 1 := measureReal_le_one (μ := τ) (s := I)
  let d : ℝ := ((g.n + 1 : ℕ) : ℝ)
  let J : ℝ := 4 * (K : ℝ) * d
  let W : ℝ := (B : ℝ) * (2 * Fintype.card Directions)
  let Q : ℝ := (H : ℝ) * ‖P‖
  let F : ℝ := 1 + Q
  have hQ : 0 ≤ Q := mul_nonneg H.coe_nonneg (norm_nonneg _)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let up : ℝ := W + (J + J ^ 2 / (2 * a)) + (2 * F + F ^ 2 / (2 * a))
  let down : ℝ := W + J * (R : ℝ) ^ 2 + (U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2 + Q * R
  let c : ℝ := up + down - Real.log q
  have hc : 0 ≤ c := by
    have hlog := Real.log_nonpos hq.le hqOne
    have hup : 0 ≤ up := by dsimp [up, W, J, d]; positivity
    have hdown : 0 ≤ down := by dsimp [down, W, J, d]; positivity
    dsimp [c]
    linarith only [hlog, hup, hdown]
  let C : ℝ≥0 := ⟨c + 1, by positivity⟩
  refine ⟨C, ?_⟩
  intro l β h κ lam hβ hh hκ hLow hHigh
  let ν₀ := higgsMatterMeasure (l := l) ν (radialHiggsMeasure ν τ)
  let : IsProbabilityMeasure ν₀ := by dsimp [ν₀]; infer_instance
  let : NeZero ν₀ := IsProbabilityMeasure.neZero ν₀
  let V : ℝ := Fintype.card (Site l)
  have hV : (1 : ℝ) ≤ V := by
    have hn : (1 : ℕ) ≤ Fintype.card (Site l) := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card (Site l) : ℝ)
    exact_mod_cast hn
  have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  let L := fun p : RadialHiggsVolume g l => gibbsLog β 0 κ lam p + h * radialHiggsSiteSource P p
  let Y := radiusSum (g := g) (l := l)
  let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
  have hLm : Measurable L := (gibbsLog_measurable β 0 κ lam).add ((siteSource_measurable P).const_mul h)
  have hrMeas (x : Site l) : Measurable (fun p : RadialHiggsVolume g l => |radius (p.2 x)|) :=
    (measurable_radius.comp ((measurable_pi_apply x).comp measurable_snd)).abs
  have hYm : Measurable Y := Finset.measurable_sum _ fun x _ => hrMeas x
  have hYpos (p : RadialHiggsVolume g l) : 0 ≤ Y p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBackground (p : RadialHiggsVolume g l) : |-β * wilsonEnergy p.1| ≤ V * W := by
    have hE := YangMills.Controls.wilsonEnergy_bound g l p.1
    have hRaw := mul_le_mul hβ hE (abs_nonneg _) B.coe_nonneg
    rw [abs_mul, abs_neg]
    convert hRaw using 1
    simp only [V, W, Fintype.card_prod, Nat.cast_mul]
    ring
  have hSource (p : RadialHiggsVolume g l) : |h * radialHiggsSiteSource P p| ≤ Q * Y p := by
    rw [abs_mul]
    exact (mul_le_mul hh (siteSource_abs_le P p) (abs_nonneg _) H.coe_nonneg).trans_eq (by
      dsimp [Q, Y]
      ring)
  have hUpper (p : RadialHiggsVolume g l) : L p + Y p ≤ V * up := by
    let J' : ℝ := 4 * |κ| * d
    have hJ' : 0 ≤ J' := by dsimp [J', d]; positivity
    have hJJ : J' ≤ J := by dsimp [J', J]; gcongr
    have hRad0 := radial_higgs_action_le κ (a / 2) (by positivity : 0 < a / 2) p
    have hRad : radialHiggsAction κ (a / 2) p ≤ V * (J + J ^ 2 / (2 * a)) := by
      refine hRad0.trans ?_
      change V * (J' + J' ^ 2 / (4 * (a / 2))) ≤ _
      rw [show 4 * (a / 2) = 2 * a by ring]
      gcongr
    have hSite (r : ℝ) : F * |r| - (lam - a / 2) * (r ^ 2 - 1) ^ 2 ≤
        2 * F + F ^ 2 / (2 * a) := by
      have hr : F * |r| ≤ F * (r ^ 2 + 1) := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (|r| - 1), sq_abs r]) hF
      have hLamHalf : (a / 2) * (r ^ 2 - 1) ^ 2 ≤ (lam - a / 2) * (r ^ 2 - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hComplete : 0 ≤ 2 * F + F ^ 2 / (2 * a) -
          (F * (r ^ 2 + 1) - (a / 2) * (r ^ 2 - 1) ^ 2) := by
        rw [show 2 * F + F ^ 2 / (2 * a) - (F * (r ^ 2 + 1) - (a / 2) * (r ^ 2 - 1) ^ 2) =
          (a / 2) * (r ^ 2 - 1 - F / a) ^ 2 by field_simp [ha.ne']; ring]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hr, hLamHalf, hComplete]
    have hSum :
        (∑ x : Site l, (F * |radius (p.2 x)| - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2)) ≤
        V * (2 * F + F ^ 2 / (2 * a)) := by
      calc
        _ ≤ ∑ _x : Site l, (2 * F + F ^ 2 / (2 * a)) := Finset.sum_le_sum fun x _ => hSite _
        _ = _ := by simp [V, nsmul_eq_mul]; ring
    have hSplit :
        radialHiggsAction κ lam p + F * Y p =
          radialHiggsAction κ (a / 2) p +
            ∑ x : Site l, (F * |radius (p.2 x)| - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold radialHiggsAction
      change _ + F * (∑ x : Site l, |radius (p.2 x)|) = _
      ring
    have hb := (le_abs_self _).trans (hBackground p)
    have hs := (le_abs_self _).trans (hSource p)
    have hDecomp : L p + Y p ≤ -β * wilsonEnergy p.1 + (radialHiggsAction κ lam p + F * Y p) := by
      dsimp [L, gibbsLog]
      dsimp [F]
      linarith only [hs]
    refine hDecomp.trans ?_
    rw [hSplit]
    calc
      _ ≤ V * W + (V * (J + J ^ 2 / (2 * a)) + V * (2 * F + F ^ 2 / (2 * a))) :=
        add_le_add hb (add_le_add hRad hSum)
      _ = V * up := by dsimp [up]; ring
  let E : Set (RadialHiggsVolume g l) := univ ×ˢ (univ.pi fun _ : Site l => (univ ×ˢ I))
  have hEm : MeasurableSet E := MeasurableSet.univ.prod
    (MeasurableSet.pi (Set.to_countable univ) fun _ _ => MeasurableSet.univ.prod measurableSet_Icc)
  have hMass : ν₀ E = (τ I) ^ Fintype.card (Site l) := by
    let F : Site l → Set (RadialHiggsValue g) := fun _ => (univ : Set g.image) ×ˢ I
    let P := Measure.pi (fun _ : Site l => radialHiggsMeasure ν τ)
    have hOne (x : Site l) : radialHiggsMeasure ν τ (F x) = τ I := by
      calc
        _ = ν univ * τ I := Measure.prod_prod (univ : Set g.image) I
        _ = _ := by rw [measure_univ, one_mul]
    have hP : P (univ.pi F) = (τ I) ^ Fintype.card (Site l) := by
      calc
        _ = ∏ x, radialHiggsMeasure ν τ (F x) := Measure.pi_pi _ _
        _ = _ := by simp only [hOne, Finset.prod_const, Finset.card_univ]
    calc
      _ = ((prior g l ν).prod P) ((univ : Set (Configuration g l)) ×ˢ univ.pi F) := rfl
      _ = (prior g l ν) univ * P (univ.pi F) := Measure.prod_prod _ _
      _ = _ := by rw [measure_univ, one_mul, hP]
  have hLower (p : RadialHiggsVolume g l) (hp : p ∈ E) : -(V * down) ≤ L p := by
    have hRadii (x : Site l) : |radius (p.2 x)| ≤ (R : ℝ) :=
      abs_le.mpr ((hp.2 x (mem_univ x)).2)
    have hOneHop (e : Site l × Axis) : -(K * (R : ℝ) ^ 2 * d) ≤ κ * hopTerm p e := by
      have hTrace : |((angular (p.2 e.1))⁻¹ * p.1 e *
          angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re| ≤ d :=
        YangMills.Controls.trace_bound g _
      have hBound : |κ * hopTerm p e| ≤ K * (R : ℝ) ^ 2 * d := by
        unfold hopTerm
        simp only [abs_mul]
        have hProd : |radius (p.2 e.1)| * |radius (p.2 (e.1 + Pi.single e.2 1))| ≤
            (R : ℝ) ^ 2 := by
          rw [pow_two]
          exact mul_le_mul (hRadii _) (hRadii _) (abs_nonneg _) (by positivity)
        rw [show |κ| * (|radius (p.2 e.1)| * |radius (p.2 (e.1 + Pi.single e.2 1))| *
           |((angular (p.2 e.1))⁻¹ * p.1 e *
             angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re|) =
           |κ| * (|radius (p.2 e.1)| * |radius (p.2 (e.1 + Pi.single e.2 1))|) *
           |((angular (p.2 e.1))⁻¹ * p.1 e *
             angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re| by ring]
        exact mul_le_mul (mul_le_mul hκ hProd (by positivity) K.coe_nonneg) hTrace
          (abs_nonneg _) (by positivity)
      exact (neg_le_neg hBound).trans (neg_abs_le _)
    have hHop : -(V * (J * (R : ℝ) ^ 2)) ≤ κ * (∑ e, hopTerm p e) := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ _e : Site l × Axis, -(K * (R : ℝ) ^ 2 * d) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, V, J, Fintype.card_prod,
            Nat.cast_mul, Axis, Fintype.card_fin]
          ring
        _ ≤ _ := Finset.sum_le_sum fun e _ => hOneHop e
    have hPotential (x : Site l) : (radius (p.2 x) ^ 2 - 1) ^ 2 ≤ ((R : ℝ) ^ 2 + 1) ^ 2 := by
      have hrSq : radius (p.2 x) ^ 2 ≤ (R : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hRadii x) 2
      have hAbs : |radius (p.2 x) ^ 2 - 1| ≤ (R : ℝ) ^ 2 + 1 :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg (radius (p.2 x)), sq_nonneg (R : ℝ)], by linarith⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    have hPot : lam * (∑ x : Site l, (radius (p.2 x) ^ 2 - 1) ^ 2) ≤
        V * ((U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _x : Site l, (U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2 :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul hHigh (hPotential x) (sq_nonneg _) U.coe_nonneg
        _ = _ := by simp [V, nsmul_eq_mul]
    have hb := (neg_le_neg (hBackground p)).trans (neg_abs_le _)
    have hYbox : Y p ≤ V * R := by
      calc
        _ ≤ ∑ _x : Site l, (R : ℝ) := Finset.sum_le_sum fun x _ => hRadii x
        _ = _ := by simp [V, nsmul_eq_mul]
    have hSrc := (neg_le_neg ((hSource p).trans (mul_le_mul_of_nonneg_left hYbox hQ))).trans
      (neg_abs_le _)
    change -(V * down) ≤ gibbsLog β 0 κ lam p + h * radialHiggsSiteSource P p
    simp only [gibbsLog, zero_mul, add_zero]
    change -(V * down) ≤ -β * wilsonEnergy p.1 +
      (κ * (∑ e, hopTerm p e) - lam * (∑ x, (radius (p.2 x) ^ 2 - 1) ^ 2)) +
      h * radialHiggsSiteSource P p
    calc
      _ = -(V * W) + (-(V * (J * (R : ℝ) ^ 2)) -
          V * ((U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2)) - Q * (V * R) := by dsimp [down]; ring
      _ ≤ _ := by linarith only [hb, hHop, hPot, hSrc]
  have hW : Integrable (fun p => Real.exp (L p)) ν₀ := by
    refine Integrable.of_bound (Real.measurable_exp.comp hLm).aestronglyMeasurable (Real.exp (V * up))
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (by linarith only [hUpper p, hYpos p])
  let Z := ∫ p, Real.exp (L p) ∂ν₀
  have hBoxExp : Real.exp (V * (Real.log q - down)) = Real.exp (-(V * down)) * q ^ Fintype.card (Site l) := by
    rw [show V * (Real.log q - down) = -(V * down) + V * Real.log q by ring, Real.exp_add,
      Real.exp_natCast_mul, Real.exp_log hq]
  have hZLower : Real.exp (V * (Real.log q - down)) ≤ Z := by
    have hDom (p : RadialHiggsVolume g l) :
        E.indicator (fun _ => Real.exp (-(V * down))) p ≤ Real.exp (L p) := by
      by_cases hp : p ∈ E
      · rw [indicator_of_mem hp]
        exact Real.exp_le_exp.mpr (hLower p hp)
      · rw [indicator_of_notMem hp]
        exact (Real.exp_pos _).le
    have hi := integral_mono ((integrable_const (Real.exp (-(V * down)))).indicator hEm) hW hDom
    rw [integral_indicator_const _ hEm, measureReal_def, hMass, ENNReal.toReal_pow, smul_eq_mul] at hi
    rw [hBoxExp, mul_comm]
    exact hi
  have hZ : 0 < Z := (Real.exp_pos _).trans_le hZLower
  have hTilt : ν₀.tilted L = μ := by
    unfold μ radialHiggsSiteSourcedGibbs
    congr 1
    funext p
    simp [L, gibbsLog]
  let : IsProbabilityMeasure μ := hTilt ▸ isProbabilityMeasure_tilted hW
  let T := fun p => Real.exp (Y p - V * c)
  have hScaled (p : RadialHiggsVolume g l) :
      L p + (Y p - V * c) ≤ V * (Real.log q - down) := calc
    _ ≤ V * up - V * c := by linarith only [hUpper p]
    _ = _ := by dsimp [c]; ring
  have hNumeratorInt : Integrable (fun p => Real.exp (L p + (Y p - V * c))) ν₀ := by
    refine Integrable.of_bound
      (Real.measurable_exp.comp (hLm.add (hYm.sub_const _))).aestronglyMeasurable
      (Real.exp (V * (Real.log q - down))) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.mpr (hScaled p)
  have hTInt : Integrable T μ := by
    rw [← hTilt]
    apply (integrable_tilted_iff hW T).mpr
    simpa only [T, smul_eq_mul, Real.exp_add] using hNumeratorInt
  have hTBound : (∫ p, T p ∂μ) ≤ 1 := by
    rw [← hTilt]
    change (∫ p, Real.exp ((fun p => Y p - V * c) p) ∂(ν₀.tilted L)) ≤ 1
    rw [integral_exp_tilted]
    apply (div_le_one hZ).mpr
    calc
      _ ≤ ∫ _p : RadialHiggsVolume g l, Real.exp (V * (Real.log q - down)) ∂ν₀ :=
        integral_mono hNumeratorInt (integrable_const _) (fun p => Real.exp_le_exp.mpr (hScaled p))
      _ = Real.exp (V * (Real.log q - down)) := by rw [integral_const, smul_eq_mul, measureReal_def,
        measure_univ, ENNReal.toReal_one, one_mul]
      _ ≤ _ := hZLower
  have hYdom (p : RadialHiggsVolume g l) : Y p ≤ V * c + T p := by
    have h := Real.add_one_le_exp (Y p - V * c)
    change Y p ≤ V * c + Real.exp (Y p - V * c)
    linarith only [h]
  have hYInt : Integrable Y μ := by
    refine ((integrable_const (V * c)).add hTInt).mono' hYm.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hYpos p)]
    exact hYdom p
  have hYMean : (∫ p, Y p ∂μ) ≤ V * c + 1 := by
    calc
      _ ≤ ∫ p, (V * c + T p) ∂μ := integral_mono hYInt ((integrable_const _).add hTInt) hYdom
      _ = V * c + ∫ p, T p ∂μ := by
        rw [integral_add (integrable_const _) hTInt, integral_const, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      _ ≤ _ := add_le_add le_rfl hTBound
  have hRadiusInt (x : Site l) : Integrable (fun p : RadialHiggsVolume g l => |radius (p.2 x)|) μ := by
    refine hYInt.mono' (hrMeas x).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact Finset.single_le_sum (fun y _ => abs_nonneg (radius (p.2 y))) (Finset.mem_univ x)
  have hSame (x y : Site l) :
      (∫ p : RadialHiggsVolume g l, |radius (p.2 y)| ∂μ) =
        (∫ p : RadialHiggsVolume g l, |radius (p.2 x)| ∂μ) := by
    let u := y - x
    have hu : x + u = y := by dsimp [u]; abel
    rw [← hTilt]
    change (∫ p : RadialHiggsVolume g l, |radius (p.2 y)| ∂(ν₀.tilted L)) =
      (∫ p : RadialHiggsVolume g l, |radius (p.2 x)| ∂(ν₀.tilted L))
    rw [integral_tilted, integral_tilted]
    have hMove := (shiftVolume_preserves ν τ u).integral_comp'
      (fun p : RadialHiggsVolume g l => (Real.exp (L p) / Z) • |radius (p.2 x)|)
    simpa only [L, Z, gibbsLog_shift, siteSource_shift, shift_matter, hu] using hMove
  refine ⟨inferInstanceAs (IsProbabilityMeasure μ), fun x => ⟨hRadiusInt x, ?_⟩⟩
  have hSum : (∫ p, Y p ∂μ) =
      ∑ y : Site l, ∫ p : RadialHiggsVolume g l, |radius (p.2 y)| ∂μ :=
    integral_finsetSum _ (fun y _ => hRadiusInt y)
  rw [hSum, Finset.sum_congr rfl (fun y _ => hSame x y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hYMean
  apply le_of_mul_le_mul_left ?_ hVpos
  calc
    _ ≤ V * c + 1 := hYMean
    _ ≤ V * c + V := add_le_add le_rfl hV
    _ = _ := by change V * c + V = V * (c + 1); ring

open private hirm_transform_measurable from Coelestis.QuantumFieldTheory.HiggsElitzurRadialMode

/-- Haar-centred observables have an expectation bounded linearly by the source
strength, uniformly over every periodic volume. -/
theorem radial_higgs_unbounded_site_source_elitzur {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      ∀ (v : Site l) (A : RadialHiggsVolume g l → ℝ) (M : ℝ),
      Measurable A → (∀ p, |A p| ≤ M) →
      (∀ p, (∫ b, A (higgsLocalTransform v b p) ∂ν) = 0) →
      |∫ p, A p ∂(radialHiggsSiteSourcedGibbs ν τ P β h κ lam)| ≤
        4 * M * |h| * ‖P‖ * C := by
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  refine ⟨C, ?_⟩
  intro l β h κ lam hβ hh hκ hLow hHigh v A M hA hBound hCent
  let priorLaw := higgsMatterMeasure (l := l) ν (radialHiggsMeasure ν τ)
  let L := fun p : RadialHiggsVolume g l =>
    -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * radialHiggsSiteSource P p
  let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
  let T := higgsLocalTransform (g := g) (X := RadialHiggsValue g) v
  let d := 2 * |h| * ‖P‖
  let D := fun p : RadialHiggsVolume g l => d * |radius (p.2 v)|
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨hProb, hMom⟩ := hC l β h κ lam hβ hh hκ hLow hHigh
  have : IsProbabilityMeasure μ := hProb
  have hW : Integrable (fun p => Real.exp (L p)) priorLaw := by
    by_contra hn
    have hZero : μ = 0 := tilted_of_not_integrable hn
    exact (IsProbabilityMeasure.neZero μ).out hZero
  have hRadius (b : g.image) (p : RadialHiggsVolume g l) (x : Site l) :
      radius ((T b p).2 x) = radius (p.2 x) :=
    smul_radius (wilsonLocalRotation v b x) (p.2 x)
  have hVariation (b : g.image) (p : RadialHiggsVolume g l) :
      |L (T b p) - L p| ≤ D p := by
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
      _ = _ := by dsimp [D, d]; ring
  have hMoment := (hMom v).1
  have hDInt : Integrable D (priorLaw.tilted L) := hMoment.const_mul d
  have hEstimate := haar_gauge_source_first_moment_bound ν priorLaw T L A D M
    (hirm_transform_measurable v)
    (higgs_local_measurePreserving v ν (radialHiggsMeasure ν τ)
      (radialHiggs_measurePreserving ν τ))
    hA hBound hCent (fun _ => mul_nonneg hd (abs_nonneg _))
    (fun b p => by change d * |radius ((T b p).2 v)| = _; rw [hRadius])
    hVariation hW hDInt
  let p₀ : RadialHiggsVolume g l := (fun _ => 1, fun _ => mkValue 1 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hBound p₀)
  refine hEstimate.trans ?_
  change 2 * M * (∫ p, d * |radius (p.2 v)| ∂μ) ≤ _
  rw [integral_const_mul]
  calc
    _ ≤ 2 * M * (d * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMom v).2 hd) (by positivity)
    _ = _ := by dsimp [d]; ring

/-- Exact periodic Gibbs laws with the unbounded site source have ordered weak
accumulation laws on the marked radial lift. Every final accumulation law
annihilates bounded continuous Haar-centred probes and preserves the
represented marked-site rotation. -/
theorem radial_higgs_site_source_ordered_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map
          (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          (∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
            (∀ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0) →
            (∫ x, A x ∂(ω₀ : Measure (RadialHiggsLiftSpace g))) = 0) ∧
          ∀ b : g.image, MeasurePreserving (radialHiggsLiftRotation b)
            (ω₀ : Measure (RadialHiggsLiftSpace g)) (ω₀ : Measure (RadialHiggsLiftSpace g)) := by
  let Kraw := RadialHiggsLiftCompact g
  let : MetricSpace Kraw := TopologicalSpace.metrizableSpaceMetric Kraw
  let Ω := RadialHiggsLiftSpace g
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  obtain ⟨D, hD⟩ := radial_higgs_unbounded_site_source_elitzur ν τ P B H K U a ha
  let finite (j n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)
  have hFin (j n : ℕ) := hC (L n) (β n) (h j) (κ n) (lam n)
    (hBeta n) (hH j) (hKappa n) (hLam n).1 (hLam n).2
  have hM (n : ℕ) := (radial_higgs_lift_intertwines (g := g) (v n)).1
  let laws (j n : ℕ) : ProbabilityMeasure Ω :=
    ⟨(finite j n).map (radialHiggsLift (v n)),
      (Measure.isProbabilityMeasure_map_iff (hM n).aemeasurable).mpr (hFin j n).1⟩
  have hRad (j n k : ℕ) :
      (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂(laws j n : Measure Ω)) ≤ C := by
    let site := radialHiggsPeriodicSite (L n) ((Encodable.decode (α := RadialHiggsLatticeSite) k).getD 0)
    have hTest : Measurable (fun z : Ω => ENNReal.ofReal |z.2 k|) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    change (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂((finite j n).map (radialHiggsLift (v n)))) ≤ C
    rw [lintegral_map hTest (hM n)]
    change (∫⁻ p, ENNReal.ofReal |radius (p.2 site)| ∂finite j n) ≤ C
    rw [← ofReal_integral_eq_lintegral_ofReal ((hFin j n).2 site).1
      (Eventually.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hFin j n).2 site).2
  let S := closure (range (fun p : ℕ × ℕ => laws p.1 p.2))
  have hCompact : IsCompact S :=
    elitzur_radial_moment_weak_compact (K := Kraw) (fun p : ℕ × ℕ => laws p.1 p.2)
      (fun _ => C) (fun p k => hRad p.1 p.2 k)
  have hMem (j n : ℕ) : laws j n ∈ S := subset_closure ⟨(j, n), rfl⟩
  refine ⟨laws, fun _ _ => rfl, ?_, ?_⟩
  · intro j
    obtain ⟨ω, _, φ, hφ, hLim⟩ := hCompact.tendsto_subseq (hMem j)
    exact ⟨ω, φ, hφ, hVolume.comp hφ.tendsto_atTop, hLim⟩
  intro ω hω
  have hStates (j : ℕ) : ω j ∈ S := by
    obtain ⟨φ, _, _, hφ⟩ := hω j
    exact isClosed_closure.mem_of_tendsto hφ (Eventually.of_forall fun n => hMem j (φ n))
  refine ⟨?_, ?_⟩
  · obtain ⟨ω₀, _, ψ, hψ, hLim⟩ := hCompact.tendsto_subseq hStates
    exact ⟨ω₀, ψ, hψ, hLim⟩
  intro ω₀ ψ hψ hLim
  have hZero (A : Ω →ᵇ ℝ) (hCent : ∀ x, (∫ b, A (radialHiggsLiftRotation b x) ∂ν) = 0) :
      (∫ x, A x ∂(ω₀ : Measure Ω)) = 0 := by
    have hBounds (j : ℕ) : |∫ x, A x ∂(ω j : Measure Ω)| ≤ 4 * ‖A‖ * |h j| * ‖P‖ * D := by
      obtain ⟨φ, _, _, hφ⟩ := hω j
      apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ A).abs
      refine Eventually.of_forall fun n => ?_
      let m := φ n
      change |∫ x, A x ∂((finite j m).map (radialHiggsLift (v m)))| ≤ _
      rw [integral_map (hM m).aemeasurable A.continuous.aestronglyMeasurable]
      exact hD (L m) (β m) (h j) (κ m) (lam m) (hBeta m) (hH j) (hKappa m)
        (hLam m).1 (hLam m).2 (v m) (A ∘ radialHiggsLift (v m)) ‖A‖
        (A.continuous.measurable.comp (hM m))
        (fun p => by simpa only [Function.comp_apply, Real.norm_eq_abs] using A.norm_coe_le_norm _)
        (fun p => by
          simpa only [Function.comp_apply, (radial_higgs_lift_intertwines (v m)).2.2.1] using
            hCent (radialHiggsLift (v m) p))
    have hBoundLim : Tendsto (fun j => 4 * ‖A‖ * |h j| * ‖P‖ * (D : ℝ)) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero, zero_mul] using
        (((hSource.abs.const_mul (4 * ‖A‖)).mul_const ‖P‖).mul_const (D : ℝ))
    have hb : Tendsto (fun j => ∫ x, A x ∂(ω j : Measure Ω)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hBounds j)
        hBoundLim
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLim A)
      (hb.comp hψ.tendsto_atTop)
  exact ⟨hZero, radial_higgs_lift_invariant_of_centered ν ω₀ hZero⟩

end Coelestis.QuantumFieldTheory
