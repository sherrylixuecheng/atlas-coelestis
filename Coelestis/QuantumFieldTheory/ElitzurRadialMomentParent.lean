import Coelestis.QuantumFieldTheory.ElitzurRadialEmbedding

/-!
# QF-29 · Uniform radial Higgs moments without a support cutoff

For the periodic Wilson and radial Higgs Gibbs law, retain a uniformly
positive quartic coefficient and uniformly bounded couplings. The radial
reference is any probability on the real line. Periodic spatial translations
give the same radial first moment at each site. A positive-reference-mass
radial box gives a partition-function lower bound exponential in the volume,
while quartic coercivity absorbs the sum of absolute radii in a corresponding
exponential numerator. The resulting first-moment bound is independent of the
lattice size and applies to the explicit Gibbs pushforwards. This discharges
the moment input of the ordered weak thermodynamic and zero-source result.
-/

set_option autoImplicit false

open Filter MeasureTheory Set YangMills YangMills.Strong
open CoelestisShared.RadialHiggsField
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

private noncomputable def radiusSum {g : GaugeGroup} {l : ℕ+} (p : RadialHiggsVolume g l) : ℝ :=
  ∑ x : Site l, |radius (p.2 x)|

private noncomputable def gibbsLog {g : GaugeGroup} {l : ℕ+}
    (β h κ lam : ℝ) (p : RadialHiggsVolume g l) : ℝ :=
  -β * wilsonEnergy p.1 + radialHiggsAction κ lam p + h * wilsonLinkSource p.1

private theorem gibbsLog_measurable {g : GaugeGroup} {l : ℕ+} (β h κ lam : ℝ) :
    Measurable (gibbsLog (g := g) (l := l) β h κ lam) := by
  exact (((YangMills.Controls.wilsonEnergy_measurable g l).comp measurable_fst).const_mul (-β)).add
    (measurable_radialHiggsAction κ lam) |>.add
      ((continuous_wilsonLinkSource.measurable.comp measurable_fst).const_mul h)

private noncomputable def hopTerm {g : GaugeGroup} {l : ℕ+}
    (p : RadialHiggsVolume g l) (e : Site l × Axis) : ℝ :=
  radius (p.2 e.1) * radius (p.2 (e.1 + Pi.single e.2 1)) *
    ((angular (p.2 e.1))⁻¹ * p.1 e * angular (p.2 (e.1 + Pi.single e.2 1))).val.val.trace.re

private noncomputable def shiftVolume {g : GaugeGroup} {l : ℕ+} (u : Site l) :
    RadialHiggsVolume g l ≃ᵐ RadialHiggsVolume g l :=
  (MeasurableEquiv.piCongrLeft (fun _ : Site l × Axis => g.image)
      (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl Axis))).symm.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : Site l => RadialHiggsValue g) (Equiv.addRight u)).symm

private theorem shift_link {g : GaugeGroup} {l : ℕ+}
    (u : Site l) (p : RadialHiggsVolume g l) (e : Site l × Axis) :
    (shiftVolume u p).1 e = p.1 (e.1 + u, e.2) := rfl

private theorem shift_matter {g : GaugeGroup} {l : ℕ+}
    (u : Site l) (p : RadialHiggsVolume g l) (x : Site l) :
    (shiftVolume u p).2 x = p.2 (x + u) := rfl

private theorem shiftVolume_preserves {g : GaugeGroup} {l : ℕ+}
    (ν : Measure g.image) [IsProbabilityMeasure ν] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (u : Site l) :
    MeasurePreserving (shiftVolume (g := g) u)
      (higgsMatterMeasure ν (radialHiggsMeasure ν τ)) (higgsMatterMeasure ν (radialHiggsMeasure ν τ)) := by
  exact
    (measurePreserving_piCongrLeft (fun _ : Site l × Axis => ν)
      (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl Axis))).symm.prod
      (measurePreserving_piCongrLeft (fun _ : Site l => radialHiggsMeasure ν τ) (Equiv.addRight u)).symm

private theorem gibbsLog_shift {g : GaugeGroup} {l : ℕ+} (u : Site l)
    (β h κ lam : ℝ) (p : RadialHiggsVolume g l) :
    gibbsLog β h κ lam (shiftVolume u p) = gibbsLog β h κ lam p := by
  have hWilson : wilsonEnergy (shiftVolume u p).1 = wilsonEnergy p.1 := by
    unfold wilsonEnergy
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl Directions)) _ _ ?_
    rintro ⟨x, e⟩
    simp [plaquette, shift_link, add_assoc, add_left_comm, add_comm]
  have hSource : wilsonLinkSource (shiftVolume u p).1 = wilsonLinkSource p.1 := by
    unfold wilsonLinkSource
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl Axis)) _ _ ?_
    rintro ⟨x, e⟩
    simp [shift_link]
  have hHop : (∑ e, hopTerm (shiftVolume u p) e) = ∑ e, hopTerm p e := by
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl Axis)) _ _ ?_
    rintro ⟨x, e⟩
    simp [hopTerm, shift_link, shift_matter, add_assoc, add_left_comm, add_comm]
  have hPot : (∑ x, (radius ((shiftVolume u p).2 x) ^ 2 - 1) ^ 2) =
      ∑ x, (radius (p.2 x) ^ 2 - 1) ^ 2 := by
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ ?_
    intro x
    simp [shift_matter]
  have hMatter : radialHiggsAction κ lam (shiftVolume u p) = radialHiggsAction κ lam p := by
    change κ * (∑ e, hopTerm (shiftVolume u p) e) -
      lam * (∑ x, (radius ((shiftVolume u p).2 x) ^ 2 - 1) ^ 2) =
      κ * (∑ e, hopTerm p e) - lam * (∑ x, (radius (p.2 x) ^ 2 - 1) ^ 2)
    rw [hHop, hPot]
  simp only [gibbsLog, hWilson, hSource, hMatter]

private theorem radialReference_box {τ : Measure ℝ} [IsProbabilityMeasure τ] :
    ∃ R : ℕ, 0 < τ (Icc (-(R : ℝ)) (R : ℝ)) := by
  by_contra! h
  have hCover : (⋃ n : ℕ, Icc (-(n : ℝ)) (n : ℝ)) = (univ : Set ℝ) := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact mem_iUnion.mpr ⟨n, abs_le.mp hn⟩
  have hz (n : ℕ) : τ (Icc (-(n : ℝ)) (n : ℝ)) = 0 := nonpos_iff_eq_zero.mp (h n)
  have hu := measure_iUnion_le (μ := τ) (fun n : ℕ => Icc (-(n : ℝ)) (n : ℝ))
  rw [hCover, measure_univ] at hu
  simpa only [hz, tsum_zero, nonpos_iff_eq_zero, one_ne_zero] using hu

set_option maxHeartbeats 1200000 in
/-- The interacting finite Gibbs laws and their periodic lifts have volume-uniform
first radial moments for an arbitrary probability reference on the real line. -/
theorem radial_higgs_uniform_first_moment {g : GaugeGroup}
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (B H K U : ℝ≥0) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ≥0, ∀ (l : ℕ+) (β h κ lam : ℝ),
      |β| ≤ B → |h| ≤ H → |κ| ≤ K → a ≤ lam → lam ≤ U →
      (∀ x : Site l,
        (∫⁻ p : RadialHiggsVolume g l, ENNReal.ofReal |radius (p.2 x)|
          ∂(radialHiggsGibbs ν τ β h κ lam)) ≤ C) ∧
      ∀ (v : Site l) (k : ℕ),
        (∫⁻ x : RadialHiggsLiftSpace g, ENNReal.ofReal |x.2 k|
          ∂((radialHiggsGibbs ν τ β h κ lam).map (radialHiggsLift v))) ≤ C := by
  obtain ⟨R, hR⟩ := radialReference_box (τ := τ)
  let I : Set ℝ := Icc (-(R : ℝ)) (R : ℝ)
  let q := (τ I).toReal
  have hq : 0 < q := ENNReal.toReal_pos hR.ne' (measure_ne_top _ _)
  have hqOne : q ≤ 1 := measureReal_le_one (μ := τ) (s := I)
  let d : ℝ := ((g.n + 1 : ℕ) : ℝ)
  let J : ℝ := 4 * (K : ℝ) * d
  let W : ℝ := (B : ℝ) * (2 * Fintype.card Directions) + (H : ℝ) * (4 * d)
  let up : ℝ := W + (J + J ^ 2 / (2 * a)) + (2 + 1 / (2 * a))
  let down : ℝ := W + J * (R : ℝ) ^ 2 + (U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2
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
  letI : IsProbabilityMeasure ν₀ := by dsimp [ν₀]; infer_instance
  letI : NeZero ν₀ := IsProbabilityMeasure.neZero ν₀
  let V : ℝ := Fintype.card (Site l)
  have hV : (1 : ℝ) ≤ V := by
    have hn : (1 : ℕ) ≤ Fintype.card (Site l) := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card (Site l) : ℝ)
    exact_mod_cast hn
  have hVpos : 0 < V := lt_of_lt_of_le zero_lt_one hV
  let L := gibbsLog (g := g) (l := l) β h κ lam
  let Y := radiusSum (g := g) (l := l)
  let μ := radialHiggsGibbs (l := l) ν τ β h κ lam
  have hLm : Measurable L := gibbsLog_measurable β h κ lam
  have hrMeas (x : Site l) : Measurable (fun p : RadialHiggsVolume g l => |radius (p.2 x)|) :=
    (measurable_radius.comp ((measurable_pi_apply x).comp measurable_snd)).abs
  have hYm : Measurable Y := Finset.measurable_sum _ fun x _ => hrMeas x
  have hYpos (p : RadialHiggsVolume g l) : 0 ≤ Y p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBackground (p : RadialHiggsVolume g l) :
      |-β * wilsonEnergy p.1 + h * wilsonLinkSource p.1| ≤ V * W := by
    have hE := YangMills.Controls.wilsonEnergy_bound g l p.1
    have hS := wilson_link_source_bound p.1
    have hRaw := calc
      |-β * wilsonEnergy p.1 + h * wilsonLinkSource p.1| ≤
          |-β * wilsonEnergy p.1| + |h * wilsonLinkSource p.1| := abs_add_le _ _
      _ ≤ (B : ℝ) * (2 * Fintype.card (Site l × Directions)) +
          (H : ℝ) * ((Fintype.card (Site l × Axis) : ℝ) * d) := by
        rw [abs_mul, abs_mul, abs_neg]
        exact add_le_add (mul_le_mul hβ hE (abs_nonneg _) B.coe_nonneg)
          (mul_le_mul hh hS (abs_nonneg _) H.coe_nonneg)
    convert hRaw using 1
    simp only [V, W, Fintype.card_prod, Nat.cast_mul, Axis, Fintype.card_fin]
    ring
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
    have hSite (r : ℝ) : |r| - (lam - a / 2) * (r ^ 2 - 1) ^ 2 ≤ 2 + 1 / (2 * a) := by
      have hr : |r| ≤ r ^ 2 + 1 := by
        nlinarith [sq_nonneg (|r| - 1), sq_abs r]
      have hLamHalf : (a / 2) * (r ^ 2 - 1) ^ 2 ≤ (lam - a / 2) * (r ^ 2 - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hComplete : 0 ≤ 2 + 1 / (2 * a) - (r ^ 2 + 1 - (a / 2) * (r ^ 2 - 1) ^ 2) := by
        rw [show (2 : ℝ) + 1 / (2 * a) - (r ^ 2 + 1 - (a / 2) * (r ^ 2 - 1) ^ 2) =
          (a / 2) * (r ^ 2 - 1 - 1 / a) ^ 2 by field_simp [ha.ne']; ring]
        exact mul_nonneg (by positivity) (sq_nonneg _)
      linarith only [hr, hLamHalf, hComplete]
    have hSum :
        (∑ x : Site l, (|radius (p.2 x)| - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2)) ≤
        V * (2 + 1 / (2 * a)) := by
      calc
        _ ≤ ∑ _x : Site l, (2 + 1 / (2 * a)) := Finset.sum_le_sum fun x _ => hSite _
        _ = _ := by simp [V, nsmul_eq_mul]; ring
    have hSplit :
        radialHiggsAction κ lam p + Y p =
          radialHiggsAction κ (a / 2) p +
            ∑ x : Site l, (|radius (p.2 x)| - (lam - a / 2) * (radius (p.2 x) ^ 2 - 1) ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold radialHiggsAction
      change _ + (∑ x : Site l, |radius (p.2 x)|) = _
      ring
    have hb := (le_abs_self _).trans (hBackground p)
    rw [show L p + Y p = (-β * wilsonEnergy p.1 + h * wilsonLinkSource p.1) +
      (radialHiggsAction κ lam p + Y p) by dsimp [L, gibbsLog]; ring, hSplit]
    calc
      _ ≤ V * W + (V * (J + J ^ 2 / (2 * a)) + V * (2 + 1 / (2 * a))) :=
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
    change -(V * down) ≤ -β * wilsonEnergy p.1 +
      (κ * (∑ e, hopTerm p e) - lam * (∑ x : Site l, (radius (p.2 x) ^ 2 - 1) ^ 2)) +
      h * wilsonLinkSource p.1
    calc
      _ = -(V * W) + (-(V * (J * (R : ℝ) ^ 2)) -
          V * ((U : ℝ) * ((R : ℝ) ^ 2 + 1) ^ 2)) := by dsimp [down]; ring
      _ ≤ _ := by linarith only [hb, hHop, hPot]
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
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hW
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
    apply (integrable_tilted_iff hW T).mpr
    simpa only [T, smul_eq_mul, Real.exp_add] using hNumeratorInt
  have hTBound : (∫ p, T p ∂μ) ≤ 1 := by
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
    change (∫ p : RadialHiggsVolume g l, |radius (p.2 y)| ∂(ν₀.tilted L)) =
      (∫ p : RadialHiggsVolume g l, |radius (p.2 x)| ∂(ν₀.tilted L))
    rw [integral_tilted, integral_tilted]
    have hMove := (shiftVolume_preserves ν τ u).integral_comp'
      (fun p : RadialHiggsVolume g l => (Real.exp (L p) / Z) • |radius (p.2 x)|)
    simpa only [L, Z, gibbsLog_shift, shift_matter, hu] using hMove
  have hSiteBound (x : Site l) :
      (∫⁻ p : RadialHiggsVolume g l, ENNReal.ofReal |radius (p.2 x)| ∂μ) ≤ C := by
    have hSum : (∫ p, Y p ∂μ) =
        ∑ y : Site l, ∫ p : RadialHiggsVolume g l, |radius (p.2 y)| ∂μ :=
      integral_finsetSum _ (fun y _ => hRadiusInt y)
    rw [hSum, Finset.sum_congr rfl (fun y _ => hSame x y), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hYMean
    have hMean : (∫ p : RadialHiggsVolume g l, |radius (p.2 x)| ∂μ) ≤ (C : ℝ) := by
      apply le_of_mul_le_mul_left ?_ hVpos
      calc
        _ ≤ V * c + 1 := hYMean
        _ ≤ V * c + V := add_le_add le_rfl hV
        _ = _ := by change V * c + V = V * (c + 1); ring
    rw [← ofReal_integral_eq_lintegral_ofReal (hRadiusInt x) (Eventually.of_forall fun _ => abs_nonneg _),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hMean
  refine ⟨hSiteBound, fun v k => ?_⟩
  have hM : Measurable (fun x : RadialHiggsLiftSpace g => ENNReal.ofReal |x.2 k|) :=
    ENNReal.measurable_ofReal.comp (((measurable_pi_apply k).comp measurable_snd).abs)
  rw [lintegral_map hM (radial_higgs_lift_intertwines (g := g) v).1]
  exact hSiteBound (radialHiggsPeriodicSite l ((Encodable.decode (α := Axis → ℤ) k).getD 0))

/-- Ordered source removal for the explicitly lifted interacting periodic laws
with an arbitrary radial probability reference. The limit does not assume
prior moments or a uniform moment estimate for the Gibbs laws. -/
theorem radial_higgs_periodic_source_removal_unbounded {g : GaugeGroup} [CompactSpace g.image]
    (ν : Measure g.image) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (L : ℕ → ℕ+) (v : ∀ n, Site (L n)) (β κ lam h : ℕ → ℝ)
    (hVolume : Tendsto (fun n => (L n : ℕ)) atTop atTop)
    (hSource : Tendsto h atTop (𝓝 0)) (B K U : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (hBeta : ∀ n, |β n| ≤ B) (hKappa : ∀ n, |κ n| ≤ K)
    (hLam : ∀ n, a ≤ lam n ∧ lam n ≤ U) :
    ∃ laws : ℕ → ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g),
      (∀ j n, (laws j n : Measure (RadialHiggsLiftSpace g)) =
        (radialHiggsGibbs ν τ (β n) (h j) (κ n) (lam n)).map (radialHiggsLift (v n))) ∧
      let Acc := fun j (ω : ProbabilityMeasure (RadialHiggsLiftSpace g)) =>
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (L (φ n) : ℕ)) atTop atTop ∧
          Tendsto (laws j ∘ φ) atTop (𝓝 ω)
      (∀ j, ∃ ω, Acc j ω) ∧
      ∀ (ω : ℕ → ProbabilityMeasure (RadialHiggsLiftSpace g)), (∀ j, Acc j (ω j)) →
        (∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
          (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
          Tendsto (fun j => ∫ x, A x ∂(ω j : Measure (RadialHiggsLiftSpace g))) atTop (𝓝 0)) ∧
        (∃ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ),
          StrictMono ψ ∧ Tendsto (ω ∘ ψ) atTop (𝓝 ω₀)) ∧
        ∀ (ω₀ : ProbabilityMeasure (RadialHiggsLiftSpace g)) (ψ : ℕ → ℕ), StrictMono ψ →
          Tendsto (ω ∘ ψ) atTop (𝓝 ω₀) →
          ∀ A : RadialHiggsLiftSpace g →ᵇ ℝ,
            (∀ x, (∫ a, A (radialHiggsLiftRotation a x) ∂ν) = 0) →
              (∫ x, A x ∂(ω₀ : Measure (RadialHiggsLiftSpace g))) = 0 := by
  obtain ⟨H₀, hH₀⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto h hSource)
  let H := Real.toNNReal H₀
  have hH (j : ℕ) : |h j| ≤ H :=
    (hH₀ (h j) ⟨j, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := radial_higgs_uniform_first_moment ν τ B H K U a ha
  exact radial_higgs_periodic_lift_source_removal ν τ L v β κ lam h hVolume
    (fun n => ha.trans_le (hLam n).1) hSource (fun _ => C)
    (fun j n k => (hC (L n) (β n) (h j) (κ n) (lam n)
      (hBeta n) (hH j) (hKappa n) (hLam n).1 (hLam n).2).2 (v n) k)


end Coelestis.QuantumFieldTheory
