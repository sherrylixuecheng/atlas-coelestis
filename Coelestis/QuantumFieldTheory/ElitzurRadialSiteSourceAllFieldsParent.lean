import Coelestis.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent

/-!
# QF-29 · All-site and bare-field limits for the unbounded radial source

The periodic radial Gibbs laws with a linear angular-radial site source have
uniform quadratic radial moments. The existing finite-window gauge comparison
can therefore be used for the same thermodynamic and zero-source selections.
Quadratic moment control also justifies expectations of linear-growth probes.
QF-29.28–31. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction ContinuousMap

namespace Coelestis.QuantumFieldTheory

open private radiusSum gibbsLog gibbsLog_measurable hopTerm shift_matter shiftVolume_preserves
  gibbsLog_shift radialReference_box from Coelestis.QuantumFieldTheory.ElitzurRadialMomentParent
open private siteSource_measurable siteSource_abs_le siteSource_shift from
  Coelestis.QuantumFieldTheory.ElitzurRadialUnboundedSourceParent

set_option maxHeartbeats 1200000 in
/-- Periodic Gibbs laws with the unbounded linear site source have a volume-uniform
second radial moment. The radial reference itself is an arbitrary probability. -/
theorem radial_higgs_site_source_uniform_second_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
      ∀ x : Site l, (∫⁻ p, ENNReal.ofReal (radius (p.2 x) ^ 2) ∂μ) ≤ C := by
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
  let Y := fun p : RadialHiggsVolume g l => ∑ x : Site l, radius (p.2 x) ^ 2
  let μ := radialHiggsSiteSourcedGibbs (l := l) ν τ P β h κ lam
  have hLm : Measurable L := (gibbsLog_measurable β 0 κ lam).add ((siteSource_measurable P).const_mul h)
  have hrMeas (x : Site l) : Measurable (fun p : RadialHiggsVolume g l => radius (p.2 x) ^ 2) :=
    (measurable_radius.comp ((measurable_pi_apply x).comp measurable_snd)).pow_const 2
  have hYm : Measurable Y := Finset.measurable_sum _ fun x _ => hrMeas x
  have hYpos (p : RadialHiggsVolume g l) : 0 ≤ Y p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBackground (p : RadialHiggsVolume g l) : |-β * wilsonEnergy p.1| ≤ V * W := by
    have hE := YangMills.Controls.wilsonEnergy_bound g l p.1
    have hRaw := mul_le_mul hβ hE (abs_nonneg _) B.coe_nonneg
    rw [abs_mul, abs_neg]
    convert hRaw using 1
    simp only [V, W, Fintype.card_prod, Nat.cast_mul]
    ring
  have hSource (p : RadialHiggsVolume g l) : |h * radialHiggsSiteSource P p| ≤ Q * radiusSum p := by
    rw [abs_mul]
    exact (mul_le_mul hh (siteSource_abs_le P p) (abs_nonneg _) H.coe_nonneg).trans_eq (by
      dsimp [Q]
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
    have hSite (r : ℝ) : F * (r ^ 2 + 1) - (lam - a / 2) * (r ^ 2 - 1) ^ 2 ≤
        2 * F + F ^ 2 / (2 * a) := by
      have hLamHalf : (a / 2) * (r ^ 2 - 1) ^ 2 ≤ (lam - a / 2) * (r ^ 2 - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hComplete : 0 ≤ 2 * F + F ^ 2 / (2 * a) -
          (F * (r ^ 2 + 1) - (a / 2) * (r ^ 2 - 1) ^ 2) := by
        rw [show 2 * F + F ^ 2 / (2 * a) - (F * (r ^ 2 + 1) - (a / 2) * (r ^ 2 - 1) ^ 2) =
          (a / 2) * (r ^ 2 - 1 - F / a) ^ 2 by field_simp [ha.ne']; ring]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hLamHalf, hComplete]
    have hSum :
        (∑ x : Site l, (F * (radius (p.2 x) ^ 2 + 1) - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2)) ≤
        V * (2 * F + F ^ 2 / (2 * a)) := by
      calc
        _ ≤ ∑ _x : Site l, (2 * F + F ^ 2 / (2 * a)) := Finset.sum_le_sum fun x _ => hSite _
        _ = _ := by simp [V, nsmul_eq_mul]; ring
    have hSplit :
        radialHiggsAction κ lam p + F * (Y p + V) =
          radialHiggsAction κ (a / 2) p +
            ∑ x : Site l, (F * (radius (p.2 x) ^ 2 + 1) - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      unfold radialHiggsAction
      dsimp [Y, V]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    have hb := (le_abs_self _).trans (hBackground p)
    have hs := (le_abs_self _).trans (hSource p)
    have hDecomp : L p + Y p ≤ -β * wilsonEnergy p.1 + (radialHiggsAction κ lam p + F * (Y p + V)) := by
      dsimp [L, gibbsLog]
      have hAbsY : radiusSum p ≤ Y p + V := by
        calc
          _ ≤ ∑ x : Site l, (radius (p.2 x) ^ 2 + 1) := Finset.sum_le_sum fun x _ => by
            nlinarith [sq_nonneg (|radius (p.2 x)| - 1), sq_abs (radius (p.2 x))]
          _ = _ := by simp [Y, V, Finset.sum_add_distrib, nsmul_eq_mul]
      have hSourceQuad := hs.trans (mul_le_mul_of_nonneg_left hAbsY hQ)
      have hVle : 0 ≤ V := hVpos.le
      dsimp [F]
      linarith only [hSourceQuad, hVle]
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
    have hYbox : radiusSum p ≤ V * R := by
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
  have hRadiusInt (x : Site l) : Integrable (fun p : RadialHiggsVolume g l => radius (p.2 x) ^ 2) μ := by
    refine hYInt.mono' (hrMeas x).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun y _ => sq_nonneg (radius (p.2 y))) (Finset.mem_univ x)
  have hSame (x y : Site l) :
      (∫ p : RadialHiggsVolume g l, radius (p.2 y) ^ 2 ∂μ) =
        (∫ p : RadialHiggsVolume g l, radius (p.2 x) ^ 2 ∂μ) := by
    let u := y - x
    have hu : x + u = y := by dsimp [u]; abel
    rw [← hTilt]
    change (∫ p : RadialHiggsVolume g l, radius (p.2 y) ^ 2 ∂(ν₀.tilted L)) =
      (∫ p : RadialHiggsVolume g l, radius (p.2 x) ^ 2 ∂(ν₀.tilted L))
    rw [integral_tilted, integral_tilted]
    have hMove := (shiftVolume_preserves ν τ u).integral_comp'
      (fun p : RadialHiggsVolume g l => (Real.exp (L p) / Z) • (radius (p.2 x) ^ 2))
    simpa only [L, Z, gibbsLog_shift, siteSource_shift, shift_matter, hu] using hMove
  change ∀ x : Site l, (∫⁻ p, ENNReal.ofReal (radius (p.2 x) ^ 2) ∂μ) ≤ C
  intro x
  have hSum : (∫ p, Y p ∂μ) =
      ∑ y : Site l, ∫ p : RadialHiggsVolume g l, radius (p.2 y) ^ 2 ∂μ :=
    integral_finsetSum _ (fun y _ => hRadiusInt y)
  rw [hSum, Finset.sum_congr rfl (fun y _ => hSame x y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hYMean
  have hMean : (∫ p : RadialHiggsVolume g l, radius (p.2 x) ^ 2 ∂μ) ≤ (C : ℝ) := by
    apply le_of_mul_le_mul_left ?_ hVpos
    calc
      _ ≤ V * c + 1 := hYMean
      _ ≤ V * c + V := add_le_add le_rfl hV
      _ = _ := by change V * c + V = V * (c + 1); ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hRadiusInt x)
    (Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hMean

open private AngleWindowSpace allAnglesLift_measurable allAnglesRotation_continuous
  angleWindow_continuous windowRotation windowRotation_continuous windowRotation_mul
  windowRotation_commutes ext_of_angle_windows from
  Coelestis.QuantumFieldTheory.ElitzurRadialAllSitesParent
open private bareGauge_joint_continuous from Coelestis.QuantumFieldTheory.ElitzurRadialBareFieldParent

/-- On the all-angle periodic lift, every ordered zero-source accumulation
law of the same thermodynamic selections preserves every fixed site rotation. -/
private theorem all_angles_site_source_invariant {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (_hω : ∀ j, Acc j (ω j)),
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsAllAnglesSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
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
  let finite (j n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)
  have hFin (j n : ℕ) := hC (L n) (β n) (h j) (κ n) (lam n)
    (hBeta n) (hH j) (hKappa n) (hLam n).1 (hLam n).2
  let law (j n : ℕ) : Measure Ω := (finite j n).map radialHiggsAllAnglesLift
  let laws (j n : ℕ) : ProbabilityMeasure Ω :=
    ⟨law j n, (Measure.isProbabilityMeasure_map_iff allAnglesLift_measurable.aemeasurable).mpr
      (hFin j n).1⟩
  have hRad (j n k : ℕ) :
      (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂(laws j n : Measure Ω)) ≤ C := by
    let site := radialHiggsPeriodicSite (L n) ((Encodable.decode (α := RadialHiggsLatticeSite) k).getD 0)
    have hMnew : Measurable (fun z : Ω => ENNReal.ofReal |z.2 k|) :=
      ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
    change (∫⁻ z : Ω, ENNReal.ofReal |z.2 k| ∂((finite j n).map radialHiggsAllAnglesLift)) ≤ C
    rw [lintegral_map hMnew allAnglesLift_measurable]
    change (∫⁻ p, ENNReal.ofReal |radius (p.2 site)| ∂finite j n) ≤ C
    rw [← ofReal_integral_eq_lintegral_ofReal ((hFin j n).2 site).1
      (Eventually.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal ((hFin j n).2 site).2
  let S := closure (range (fun p : ℕ × ℕ => laws p.1 p.2))
  have hCompact : IsCompact S :=
    elitzur_radial_moment_weak_compact (K := Kraw) (fun p : ℕ × ℕ => laws p.1 p.2)
      (fun _ => C) (fun p k => hRad p.1 p.2 k)
  have hMem (j n : ℕ) : laws j n ∈ S := subset_closure ⟨(j, n), rfl⟩
  refine ⟨laws, fun j n => rfl, ?_, ?_⟩
  · intro j
    obtain ⟨ω, _, φ, hφ, hLim⟩ := hCompact.tendsto_subseq (hMem j)
    exact ⟨ω, φ, hφ, hVolume.comp hφ.tendsto_atTop, hLim⟩
  · intro ω hω
    have hStates (j : ℕ) : ω j ∈ S := by
      obtain ⟨φ, _, _, hφ⟩ := hω j
      exact isClosed_closure.mem_of_tendsto hφ (Eventually.of_forall fun n => hMem j (φ n))
    refine ⟨?_, ?_⟩
    · obtain ⟨ω₀, _, ψ, hψ, hLim⟩ := hCompact.tendsto_subseq hStates
      exact ⟨ω₀, ψ, hψ, hLim⟩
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
    have hFinite : ∀ᶠ n in atTop, ∀ j : ℕ,
        |∫ z, A z ∂(laws j n : Measure Ω)| ≤
          4 * ‖A‖ * |h j| * ‖P‖ * D := by
      filter_upwards [radial_higgs_angle_window_eventually_equivariant (g := g)
        L hVolume x s] with n hn
      intro j
      change |∫ z, A z ∂(law j n)| ≤ _
      change |∫ z, A z ∂((finite j n).map radialHiggsAllAnglesLift)| ≤ _
      rw [integral_map allAnglesLift_measurable.aemeasurable A.continuous.aestronglyMeasurable]
      apply hD (L n) (β n) (h j) (κ n) (lam n)
        (hBeta n) (hH j) (hKappa n) (hLam n).1 (hLam n).2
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
    have hStateBound (j : ℕ) : |∫ z, A z ∂(ω j : Measure Ω)| ≤ 4 * ‖A‖ * |h j| * ‖P‖ * D := by
      obtain ⟨φ, hφ, _, hLimj⟩ := hω j
      have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLimj A
      apply le_of_tendsto hExp.abs
      exact (hφ.tendsto_atTop.eventually hFinite).mono (fun n hn => hn j)
    have hSmall : Tendsto (fun j => 4 * ‖A‖ * |h j| * ‖P‖ * (D : ℝ)) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero, zero_mul] using
        (((hSource.abs.const_mul (4 * ‖A‖)).mul_const ‖P‖).mul_const (D : ℝ))
    have hVanishing : Tendsto (fun j => ∫ z, A z ∂(ω j : Measure Ω)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => by simpa only [Real.norm_eq_abs] using hStateBound j) hSmall
    have hZero : (∫ z, A z ∂μ) = 0 := by
      have hExp := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLim A
      exact tendsto_nhds_unique hExp (hVanishing.comp hψ.tendsto_atTop)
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


/-- The two ordered weak selections of the exact lifted periodic Gibbs laws with the unbounded angular-radial site source
give the same selections of their periodic bare-field pushforwards. Each
resulting bare-field law is invariant under every lattice gauge field and
annihilates integrable probes with almost-everywhere zero local Haar average. -/
theorem radial_higgs_unbounded_source_all_fields_limit {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P : g.image →ᵇ ℝ) (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsAllAnglesSpace g))
      (push : ProbabilityMeasure (RadialHiggsAllAnglesSpace g) →
        ProbabilityMeasure (RadialHiggsBareSpace g)),
      (∀ ω, (push ω : Measure (RadialHiggsBareSpace g)) =
        (ω : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) ∧
      (∀ j n, (laws j n : Measure (RadialHiggsAllAnglesSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map radialHiggsAllAnglesLift) ∧
      (∀ j n, (push (laws j n) : Measure (RadialHiggsBareSpace g)) =
        (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map radialHiggsBarePeriodic) ∧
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
          (∀ (x : RadialHiggsLatticeSite) (b : g.image),
            MeasurePreserving (radialHiggsAllAnglesRotation x b)
              (ω₀ : Measure (RadialHiggsAllAnglesSpace g)) (ω₀ : Measure (RadialHiggsAllAnglesSpace g))) ∧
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
    all_angles_site_source_invariant ν τ P L β κ lam h hVolume hSource
      B K U a ha hBeta hKappa hLam
  refine ⟨laws, push, fun _ => rfl, hLaws, ?_, hFixed, ?_, ?_⟩
  · intro j n
    change ((laws j n : Measure (RadialHiggsAllAnglesSpace g)).map radialHiggsBareReconstruct) = _
    rw [hLaws, Measure.map_map hC.measurable allAnglesLift_measurable]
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
    refine ⟨(hPush.tendsto ω₀).comp hLim, hEvery ω₀ ψ hψ hLim, hInv, ?_⟩
    intro x F hF hCent
    exact (radial_higgs_bare_haar_projection ν μ x (fun b => hInv (radialHiggsSiteField x b)) F hF).trans
      (integral_eq_zero_of_ae hCent)

private noncomputable def sourceClip (T y : ℝ) : ℝ := T * y / (T + |y|)

private theorem sourceClip_abs (T y : ℝ) (hT : 0 < T) : |sourceClip T y| ≤ T := by
  have hDen : 0 < T + |y| := add_pos_of_pos_of_nonneg hT (abs_nonneg _)
  unfold sourceClip
  rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos hDen, div_le_iff₀ hDen]
  nlinarith only [mul_nonneg hT.le hT.le]

private theorem sourceClip_error (T y : ℝ) (hT : 0 < T) : |y - sourceClip T y| ≤ y ^ 2 / T := by
  have hDen : 0 < T + |y| := add_pos_of_pos_of_nonneg hT (abs_nonneg _)
  rw [show y - sourceClip T y = y * |y| / (T + |y|) by
    unfold sourceClip
    field_simp [hDen.ne']
    ring, abs_div, abs_mul, abs_abs, abs_of_pos hDen, ← pow_two, sq_abs]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hT (le_add_of_nonneg_right (abs_nonneg _))

/-- Under a uniform square-moment bound, weak convergence transports the
expectation of a continuous real probe, even when the probe is unbounded. -/
theorem weak_expectation_tendsto_of_square_moment {Ω : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    (states : ℕ → ProbabilityMeasure Ω) (state : ProbabilityMeasure Ω)
    (hWeak : Tendsto states atTop (𝓝 state)) (F : Ω → ℝ) (hF : Continuous F) (C : ℝ≥0)
    (hSquare : ∀ n, (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(states n : Measure Ω)) ≤ C) :
    (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(state : Measure Ω)) ≤ C ∧
    Integrable F (state : Measure Ω) ∧
    Tendsto (fun n => ∫ p, F p ∂(states n : Measure Ω)) atTop
      (𝓝 (∫ p, F p ∂(state : Measure Ω))) := by
  let μ := (state : Measure Ω)
  have hLimit : (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂μ) ≤ C := by
    have hContinuous : Continuous (fun p => F p ^ 2) := hF.pow 2
    have hLower := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hContinuous (fun p => sq_nonneg (F p))
      (fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak hU)
    refine hLower.trans ?_
    have hMono : liminf (fun n => ∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(states n : Measure Ω)) atTop ≤
        liminf (fun _ : ℕ => (C : ℝ≥0∞)) atTop :=
      liminf_le_liminf (Eventually.of_forall hSquare)
    simpa only [liminf_const] using hMono
  have hMom (η : Measure Ω) [IsProbabilityMeasure η]
      (hη : (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂η) ≤ C) :
      Integrable F η ∧ Integrable (fun p => F p ^ 2) η ∧ (∫ p, F p ^ 2 ∂η) ≤ C := by
    have hSqI : Integrable (fun p => F p ^ 2) η := by
      refine ⟨(hF.pow 2).measurable.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      exact hη.trans_lt ENNReal.coe_lt_top
    have hFI : Integrable F η := by
      refine ((integrable_const (1 : ℝ)).add hSqI).mono' hF.measurable.aestronglyMeasurable
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      change |F p| ≤ 1 + F p ^ 2
      nlinarith [sq_abs (F p), sq_nonneg (|F p| - 1), abs_nonneg (F p)]
    refine ⟨hFI, hSqI, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C),
      ofReal_integral_eq_lintegral_ofReal hSqI (Eventually.of_forall fun p => sq_nonneg _),
      ENNReal.ofReal_coe_nnreal]
    exact hη
  refine ⟨hLimit, (hMom μ hLimit).1, ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let T : ℝ := 3 * ((C : ℝ) + 1) / ε
  have hT : 0 < T := by dsimp [T]; positivity
  let soft (p : Ω) := sourceClip T (F p)
  have hs (p : Ω) : 0 < T + |F p| := add_pos_of_pos_of_nonneg hT (abs_nonneg _)
  have hSoft : Continuous soft :=
    (continuous_const.mul hF).div (continuous_const.add hF.abs) (fun p => (hs p).ne')
  have hSoftB (p : Ω) : |soft p| ≤ T := sourceClip_abs T (F p) hT
  let clip : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨soft, hSoft⟩ (2 * T) fun p q => by
    change dist (soft p) (soft q) ≤ 2 * T
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hSoftB p, hSoftB q])
  have hSoftError (p : Ω) : |F p - clip p| ≤ F p ^ 2 / T :=
    sourceClip_error T (F p) hT
  have hErr (η : Measure Ω) [IsProbabilityMeasure η]
      (hη : (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂η) ≤ C) :
      |(∫ p, F p ∂η) - (∫ p, clip p ∂η)| ≤ (C : ℝ) / T := by
    obtain ⟨hFI, hSqI, hM⟩ := hMom η hη
    have hCI := BoundedContinuousFunction.integrable η clip
    rw [← integral_sub hFI hCI]
    calc
      _ ≤ ∫ p, |F p - clip p| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ p, F p ^ 2 / T ∂η :=
        integral_mono (hFI.sub hCI).abs (hSqI.div_const T) hSoftError
      _ ≤ (C : ℝ) / T := by
        simp_rw [div_eq_mul_inv]
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hM (inv_nonneg.mpr hT.le)
  have hTiny : (C : ℝ) / T < ε / 3 := by
    apply (div_lt_iff₀ hT).2
    dsimp only [T]
    have he : ε ≠ 0 := hε.ne'
    field_simp [he]
    linarith
  have hConv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak clip
  filter_upwards [Metric.tendsto_nhds.1 hConv (ε / 3) (by positivity)] with n hn
  simp only [Real.dist_eq] at hn ⊢
  have h1 := (hErr (states n : Measure Ω) (hSquare n)).trans_lt hTiny
  have h3 := (hErr μ hLimit).trans_lt hTiny
  have hTri := abs_sub_le (∫ p, F p ∂(states n : Measure Ω))
    (∫ p, clip p ∂(states n : Measure Ω)) (∫ p, F p ∂μ)
  have hTri' := abs_sub_le (∫ p, clip p ∂(states n : Measure Ω))
    (∫ p, clip p ∂μ) (∫ p, F p ∂μ)
  rw [abs_sub_comm (∫ p, clip p ∂μ) (∫ p, F p ∂μ)] at hTri'
  linarith only [h1, h3, hn, hTri, hTri']

/-- Local linear radial Higgs order parameter with the angular Haar component removed. -/
noncomputable def radialHiggsBareOrderParameter {g : GaugeGroup} (ν : Measure g.image)
    (x : RadialHiggsLatticeSite) (Q : g.image →ᵇ ℝ) (p : RadialHiggsBareSpace g) : ℝ :=
  (p.2 x).2 * (Q (p.2 x).1 - ∫ b, Q b ∂ν)

/-- Actual finite-volume expectations of the local linear-growth Higgs order
parameter converge along every selected fixed-source bare-field subsequence.
They vanish through the subsequent zero-source limit, and the final expectation
is the limit of the expectations on the second selected subsequence. -/
theorem radial_higgs_unbounded_source_order_parameter_vanishes {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (P Q : g.image →ᵇ ℝ) (x : RadialHiggsLatticeSite)
    (L : ℕ → ℕ+) (β κ lam h : ℕ → ℝ) (hSource : Tendsto h atTop (𝓝 0))
    (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U)
    (laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsBareSpace g))
    (hLaw : ∀ j n, (laws j n : Measure (RadialHiggsBareSpace g)) =
      (radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)).map
        radialHiggsBarePeriodic)
    (ω : ℕ → ProbabilityMeasure (RadialHiggsBareSpace g)) (φ : ℕ → ℕ → ℕ)
    (hFirst : ∀ j, Tendsto (laws j ∘ φ j) atTop (𝓝 (ω j)))
    (ω₀ : ProbabilityMeasure (RadialHiggsBareSpace g)) (ψ : ℕ → ℕ) (hSub : StrictMono ψ)
    (hSecond : Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) :
    let F := radialHiggsBareOrderParameter ν x Q
    (∀ j, Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p)
      ∂(radialHiggsSiteSourcedGibbs (l := L (φ j n)) ν τ P (β (φ j n)) (h j) (κ (φ j n)) (lam (φ j n))))
      atTop (𝓝 (∫ p, F p ∂(ω j : Measure (RadialHiggsBareSpace g))))) ∧
    Tendsto (fun j => ∫ p, F p ∂(ω j : Measure (RadialHiggsBareSpace g))) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ p, F p ∂(ω (ψ j) : Measure (RadialHiggsBareSpace g))) atTop
      (𝓝 (∫ p, F p ∂(ω₀ : Measure (RadialHiggsBareSpace g)))) ∧
    Integrable F (ω₀ : Measure (RadialHiggsBareSpace g)) ∧
    (∫ p, F p ∂(ω₀ : Measure (RadialHiggsBareSpace g))) = 0 := by
  let Ω := RadialHiggsBareSpace g
  let Qc : g.image →ᵇ ℝ := Q - BoundedContinuousFunction.const _ (∫ b, Q b ∂ν)
  let F := radialHiggsBareOrderParameter ν x Q
  have hQC : (∫ b, Qc b ∂ν) = 0 := by
    change (∫ b, Q b - (∫ t, Q t ∂ν) ∂ν) = 0
    rw [integral_sub (BoundedContinuousFunction.integrable ν Q) (integrable_const _)]
    simp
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
  obtain ⟨D, hD⟩ := radial_higgs_unbounded_site_source_elitzur ν τ P B H K U a ha
  obtain ⟨N, hN⟩ := radial_higgs_site_source_uniform_first_moment ν τ P B H K U a ha
  let finite (j n : ℕ) := radialHiggsSiteSourcedGibbs (l := L n) ν τ P (β n) (h j) (κ n) (lam n)
  let v (n : ℕ) := radialHiggsPeriodicSite (L n) x
  have hR2 (j n : ℕ) : (∫⁻ p, ENNReal.ofReal (radius (p.2 (v n)) ^ 2) ∂finite j n) ≤ C :=
    hC (L n) (β n) (h j) (κ n) (lam n) (hBeta n) (hH j) (hKappa n) (hLam n).1 (hLam n).2 (v n)
  let Q2 : ℝ≥0 := ⟨‖Qc‖ ^ 2, by positivity⟩
  let E := Q2 * C
  have hAQ (y : g.image) : |Qc y| ≤ ‖Qc‖ := by
    simpa only [Real.norm_eq_abs] using Qc.norm_coe_le_norm y
  have hSquare (j n : ℕ) : (∫⁻ p, ENNReal.ofReal (F p ^ 2) ∂(laws j n : Measure Ω)) ≤ E := by
    have hFm : Measurable (fun p : Ω => ENNReal.ofReal (F p ^ 2)) :=
      ENNReal.measurable_ofReal.comp (hFC.pow 2).measurable
    rw [hLaw, lintegral_map hFm hPer]
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal (‖Qc‖ ^ 2 * radius (p.2 (v n)) ^ 2) ∂finite j n := by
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
        exact mul_le_mul' le_rfl (hR2 j n)
  have hFirstExp (j : ℕ) := weak_expectation_tendsto_of_square_moment
    (laws j ∘ φ j) (ω j) (hFirst j) F hFC E (fun n => hSquare j (φ j n))
  have hSecondExp := weak_expectation_tendsto_of_square_moment (ω ∘ ψ) ω₀ hSecond F hFC E
    (fun j => (hFirstExp (ψ j)).1)
  have hActual (j : ℕ) :
      Tendsto (fun n => ∫ p, F (radialHiggsBarePeriodic p) ∂finite j (φ j n)) atTop
        (𝓝 (∫ p, F p ∂(ω j : Measure Ω))) := by
    have hEq (n : ℕ) :
        (∫ p, F p ∂(laws j (φ j n) : Measure Ω)) =
          (∫ p, F (radialHiggsBarePeriodic p) ∂finite j (φ j n)) := by
      rw [hLaw, integral_map hPer.aemeasurable hFC.aestronglyMeasurable]
    simpa only [Function.comp_apply, hEq] using (hFirstExp j).2.2
  have hFiniteBound (T : ℝ) (hT : 0 < T) (j n : ℕ) :
      |∫ p, F (radialHiggsBarePeriodic p) ∂finite j n| ≤
        ‖Qc‖ / T * C + (4 * (T * ‖Qc‖) * |h j| * ‖P‖ * D) := by
    let v₀ := v n
    let R := fun p : RadialHiggsVolume g (L n) => radius (p.2 v₀)
    let Θ := fun p : RadialHiggsVolume g (L n) => angular (p.2 v₀)
    let A := fun p => sourceClip T (R p) * Qc (Θ p)
    have hR : Measurable R := measurable_radius.comp ((measurable_pi_apply v₀).comp measurable_snd)
    have hΘ : Measurable Θ := measurable_angular.comp ((measurable_pi_apply v₀).comp measurable_snd)
    have hAm : Measurable A :=
      (((hR.const_mul T).div (hR.abs.const_add T))).mul (Qc.continuous.measurable.comp hΘ)
    have hAb (p : RadialHiggsVolume g (L n)) : |A p| ≤ T * ‖Qc‖ := by
      rw [show A p = sourceClip T (R p) * Qc (Θ p) from rfl, abs_mul]
      exact mul_le_mul (sourceClip_abs T (R p) hT) (hAQ _) (abs_nonneg _) hT.le
    have hAc (p : RadialHiggsVolume g (L n)) : (∫ b, A (higgsLocalTransform v₀ b p) ∂ν) = 0 := by
      have hAct (b : g.image) : A (higgsLocalTransform v₀ b p) =
          sourceClip T (R p) * Qc (b * Θ p) := by
        change sourceClip T (radius (wilsonLocalRotation v₀ b v₀ • p.2 v₀)) *
            Qc (angular (wilsonLocalRotation v₀ b v₀ • p.2 v₀)) = _
        simp [smul_radius, smul_angular, wilsonLocalRotation, R, Θ]
      simp_rw [hAct]
      rw [integral_const_mul, integral_mul_right_eq_self (μ := ν) (fun b => Qc b), hQC, mul_zero]
    have hBound := hD (L n) (β n) (h j) (κ n) (lam n) (hBeta n) (hH j) (hKappa n)
      (hLam n).1 (hLam n).2 v₀ A (T * ‖Qc‖) hAm hAb hAc
    have hP := hN (L n) (β n) (h j) (κ n) (lam n) (hBeta n) (hH j) (hKappa n)
      (hLam n).1 (hLam n).2
    have : IsProbabilityMeasure (finite j n) := hP.1
    have hAI : Integrable A (finite j n) := Integrable.of_bound hAm.aestronglyMeasurable _
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hAb p)
    have hFI : Integrable (fun p => F (radialHiggsBarePeriodic p)) (finite j n) := by
      refine ((hP.2 v₀).1.const_mul ‖Qc‖).mono'
        (hFC.measurable.comp hPer).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      change ‖R p * Qc (Θ p)‖ ≤ ‖Qc‖ * |R p|
      rw [Real.norm_eq_abs, abs_mul, mul_comm ‖Qc‖]
      exact mul_le_mul_of_nonneg_left (hAQ _) (abs_nonneg _)
    have hRI : Integrable (fun p => R p ^ 2) (finite j n) := by
      refine ⟨(hR.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
      exact (hR2 j n).trans_lt ENNReal.coe_lt_top
    have hRImean : (∫ p, R p ^ 2 ∂finite j n) ≤ (C : ℝ) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg C),
        ofReal_integral_eq_lintegral_ofReal hRI (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.ofReal_coe_nnreal]
      exact hR2 j n
    have hErr (p : RadialHiggsVolume g (L n)) :
        |F (radialHiggsBarePeriodic p) - A p| ≤ ‖Qc‖ / T * R p ^ 2 := by
      change |R p * Qc (Θ p) - sourceClip T (R p) * Qc (Θ p)| ≤ _
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul (sourceClip_error T (R p) hT) (hAQ _) (abs_nonneg _)
        (div_nonneg (sq_nonneg _) hT.le)).trans_eq (by ring)
    have hExpErr : |(∫ p, F (radialHiggsBarePeriodic p) ∂finite j n) -
        (∫ p, A p ∂finite j n)| ≤ ‖Qc‖ / T * C := by
      rw [← integral_sub hFI hAI]
      calc
        _ ≤ ∫ p, |F (radialHiggsBarePeriodic p) - A p| ∂finite j n := abs_integral_le_integral_abs
        _ ≤ ∫ p, (‖Qc‖ / T) * R p ^ 2 ∂finite j n :=
          integral_mono (hFI.sub hAI).abs (hRI.const_mul _) hErr
        _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hRImean (div_nonneg (norm_nonneg _) hT.le)
    have hTri := abs_sub_le (∫ p, F (radialHiggsBarePeriodic p) ∂finite j n) (∫ p, A p ∂finite j n) 0
    simp only [sub_zero] at hTri
    exact hTri.trans (add_le_add hExpErr hBound)
  have hVanishing : Tendsto (fun j => ∫ p, F p ∂(ω j : Measure Ω)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    let T : ℝ := 2 * (‖Qc‖ * (C : ℝ) + 1) / ε
    have hT : 0 < T := by dsimp [T]; positivity
    have hTail : ‖Qc‖ / T * (C : ℝ) < ε / 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hT]
      dsimp only [T]
      field_simp [hε.ne']
      linarith
    have hSourceSmall : Tendsto (fun j => 4 * (T * ‖Qc‖) * |h j| * ‖P‖ * (D : ℝ)) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero, zero_mul] using
        (((hSource.abs.const_mul (4 * (T * ‖Qc‖))).mul_const ‖P‖).mul_const (D : ℝ))
    filter_upwards [Metric.tendsto_nhds.1 hSourceSmall (ε / 2) (by positivity)] with j hj
    simp only [Real.dist_eq, sub_zero] at hj ⊢
    have hLimitBound := le_of_tendsto (hActual j).abs
      (Eventually.of_forall fun n => hFiniteBound T hT j (φ j n))
    exact hLimitBound.trans_lt (by linarith only [hTail, le_abs_self (4 * (T * ‖Qc‖) * |h j| * ‖P‖ * D), hj])
  have hψ : Tendsto ψ atTop atTop := by
    -- The ordered selections supply a subsequence.
    exact hSub.tendsto_atTop
  exact ⟨hActual, hVanishing, hSecondExp.2.2, hSecondExp.2.1,
    tendsto_nhds_unique hSecondExp.2.2 (hVanishing.comp hψ)⟩

end Coelestis.QuantumFieldTheory
