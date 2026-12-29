import Coelestis.Elasticity.EshelbyWeightedConfocalPolynomial
import Coelestis.Elasticity.EshelbyEllipsoidFarField

/-!
# EA-14 · Weighted confocal tails and their bulk density

For positive semiaxes, the positive-part integrand over the nonnegative
parameter half-line agrees with the weighted confocal integral from the
actual cutoff. Its clipped parameter derivative is absolutely integrable
and integrates to minus the corresponding ellipsoidal density, for each
positive integer density power. Dominated convergence gives continuity, and
the homogeneous confocal bound gives spatial decay. The weighted expression
is from Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, with
the normalized Newtonian convention. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

/-- Weighted confocal potential with the actual spatially varying cutoff. -/
noncomputable def eshelbyWeightedConfocalPotential (a x : Fin 3 → ℝ) (m : ℕ) : ℝ :=
  eshelbyFixedWeightedConfocalPotential a x m (eshelbyExteriorConfocalParameter a x)

/-- The parameter derivative on positive-deficit layers, extended by zero elsewhere. -/
noncomputable def eshelbyWeightedConfocalClippedDerivative (a x : Fin 3 → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  if 0 < eshelbyConfocalDeficit a x s then
    deriv (fun t => eshelbyConfocalWeight a t * eshelbyConfocalDeficit a x t ^ m) s else 0

private abbrev Cartesian := Fin 3 → ℝ

private theorem weighted_tail_weight_nonneg (a : Cartesian) {s : ℝ} (hs : 0 ≤ s) (ha : ∀ i, 0 < a i) :
    0 ≤ eshelbyConfocalWeight a s := by
  unfold eshelbyConfocalWeight
  exact Finset.prod_nonneg fun i _ => mul_nonneg (ha i).le
    (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hs) _)

private theorem weighted_tail_weight_integrable (a : Cartesian) (ha : ∀ i, 0 < a i) :
    IntegrableOn (eshelbyConfocalWeight a) (Ioi 0) := by
  simpa using (eshelby_interior_confocal_quadratic a ha 0).1

private theorem weighted_tail_weight_measurable (a : Cartesian) : Measurable (eshelbyConfocalWeight a) := by
  unfold eshelbyConfocalWeight
  simp only [Fin.prod_univ_three]
  fun_prop

private theorem weighted_tail_level_strictAnti (a x : Cartesian) (ha : ∀ i, 0 < a i)
    (hx : x ≠ 0) : StrictAntiOn (eshelbyConfocalLevel a x) (Ici (0 : ℝ)) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  intro s hs t _ hst
  have hPos (j : Fin 3) : 0 < a j ^ 2 + s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha j)) hs
  apply Finset.sum_lt_sum
  · intro j _
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hPos j) (add_le_add le_rfl hst.le)
  · exact ⟨i, Finset.mem_univ i,
      div_lt_div_of_pos_left (sq_pos_of_ne_zero hi) (hPos i) (add_lt_add_of_le_of_lt le_rfl hst)⟩

private theorem weighted_tail_cutoff_nonneg (a x : Cartesian) (ha : ∀ i, 0 < a i) :
    0 ≤ eshelbyExteriorConfocalParameter a x := by
  by_cases hx : eshelbyConfocalLevel a x 0 ≤ 1
  · rw [(eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx).1]
  · exact (eshelby_exterior_confocal_parameter_unique a x ha (lt_of_not_ge hx)).1.le

private theorem weighted_tail_support (a x : Cartesian) (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 < s) :
    0 < eshelbyConfocalDeficit a x s ↔ eshelbyExteriorConfocalParameter a x < s := by
  unfold eshelbyConfocalDeficit
  rw [sub_pos]
  by_cases hx : eshelbyConfocalLevel a x 0 ≤ 1
  · rw [(eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx).1]
    refine ⟨fun _ => hs, fun _ => ?_⟩
    by_cases h0 : x = 0
    · simp [h0, eshelbyConfocalLevel]
    · exact (weighted_tail_level_strictAnti a x ha h0 (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr hs.le) hs).trans_le hx
  · have hExt := lt_of_not_ge hx
    have h0 : x ≠ 0 := fun h => by
      norm_num [h, eshelbyConfocalLevel] at hExt
    have ⟨ht, hRoot, _⟩ := eshelby_exterior_confocal_parameter_unique a x ha hExt
    have hStrict := weighted_tail_level_strictAnti a x ha h0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra! hle
      have hGe := hStrict.antitoneOn (mem_Ici.mpr hs.le) (mem_Ici.mpr ht.le) hle
      rw [hRoot] at hGe
      exact h.not_ge hGe
    · exact (hStrict (mem_Ici.mpr ht.le) (mem_Ici.mpr hs.le) h).trans_le hRoot.le

private theorem weighted_tail_deficit_le_one (a x : Cartesian) {s : ℝ} (hs : 0 ≤ s) :
    eshelbyConfocalDeficit a x s ≤ 1 := by
  unfold eshelbyConfocalDeficit eshelbyConfocalLevel
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by positivity))

private theorem weighted_tail_clipped_kernel_measurable (a x : Cartesian) (m : ℕ) :
    Measurable (fun s => eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)) := by
  apply (weighted_tail_weight_measurable a).mul
  unfold eshelbyConfocalDeficit eshelbyConfocalLevel
  fun_prop

private theorem weighted_tail_clipped_kernel_bound (a x : Cartesian) (ha : ∀ i, 0 < a i)
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)‖ ≤ eshelbyConfocalWeight a s := by
  have h0 : 0 ≤ max 0 (eshelbyConfocalDeficit a x s) := le_max_left _ _
  have h1 : max 0 (eshelbyConfocalDeficit a x s) ≤ 1 := max_le zero_le_one (weighted_tail_deficit_le_one a x hs)
  have hW := weighted_tail_weight_nonneg a hs ha
  rw [Real.norm_of_nonneg (mul_nonneg hW (pow_nonneg h0 _))]
  exact mul_le_of_le_one_right hW (pow_le_one₀ h0 h1)

/-- Clipping on the nonnegative half-line implements the actual cutoff. -/
theorem eshelby_weighted_confocal_clipped_representation (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) :
    let K := fun s => eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)
    IntegrableOn K (Ioi 0) ∧ eshelbyWeightedConfocalPotential a x m =
      (4 * ((m : ℝ) + 1))⁻¹ * ∫ s in Ioi 0, K s := by
  let l := eshelbyExteriorConfocalParameter a x
  let K := fun s => eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)
  let P := fun s => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)
  have hl : 0 ≤ l := weighted_tail_cutoff_nonneg a x ha
  have hEq : (∫ s in Ioi (0 : ℝ), K s) = ∫ s in Ioi l, P s := by
    calc
      _ = ∫ s in Ioi (0 : ℝ), (Ioi l).indicator P s := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        have hSupp := weighted_tail_support a x ha (mem_Ioi.mp hs)
        by_cases h : s ∈ Ioi l
        · simp only [K, P, indicator_of_mem h, max_eq_right (hSupp.mpr h).le]
        · simp [K, indicator_of_notMem h, max_eq_left (not_lt.mp fun h' => h (hSupp.mp h'))]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          inter_eq_left.mpr (Ioi_subset_Ioi_iff.mpr hl)]
  refine ⟨(weighted_tail_weight_integrable a ha).mono'
    (weighted_tail_clipped_kernel_measurable a x m).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact weighted_tail_clipped_kernel_bound a x ha m hs.le
  · unfold eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential
    rw [hEq]

/-- A single integrable weight majorizes the clipped parameter derivative uniformly in space. -/
theorem eshelby_weighted_confocal_clipped_derivative_bound (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ‖eshelbyWeightedConfocalClippedDerivative a x m s‖ ≤
      ((m : ℝ) + 1 / 2) * (∑ i, (a i ^ 2)⁻¹) * eshelbyConfocalWeight a s := by
  let W := eshelbyConfocalWeight a s
  let D (i : Fin 3) := a i ^ 2 + s
  let S := ∑ i, (a i ^ 2)⁻¹
  let S₁ := ∑ i, (D i)⁻¹
  let S₂ := ∑ i, x i ^ 2 / D i ^ 2
  let f := eshelbyConfocalDeficit a x s
  have hW : 0 ≤ W := weighted_tail_weight_nonneg a hs ha
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (sq_nonneg _)
  by_cases hf : 0 < f
  · have hDen (i : Fin 3) : 0 < D i := add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) hs
    have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hDen i).le
    have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hS₁le : S₁ ≤ S := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [one_div] using
        one_div_le_one_div_of_le (sq_pos_of_pos (ha i)) (le_add_of_nonneg_right hs)
    have hS₂le : S₂ ≤ S₁ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hTerm : x i ^ 2 / D i ≤ 1 := by
        have hQ : eshelbyConfocalLevel a x s < 1 := sub_pos.mp hf
        exact (Finset.single_le_sum (f := fun j => x j ^ 2 / D j)
          (fun j _ => div_nonneg (sq_nonneg _) (hDen j).le) (Finset.mem_univ i)).trans hQ.le
      rw [pow_two (D i), ← div_div, ← one_div]
      exact div_le_div_of_nonneg_right hTerm (hDen i).le
    have hF := weighted_tail_deficit_le_one a x hs
    have hA0 : 0 ≤ (W / 2) * S₁ * f ^ m := mul_nonneg (mul_nonneg (by positivity) hS₁) (pow_nonneg hf.le _)
    have hB0 : 0 ≤ W * (m : ℝ) * f ^ (m - 1) * S₂ := by positivity
    have hA : (W / 2) * S₁ * f ^ m ≤ (W / 2) * S :=
      (mul_le_of_le_one_right (mul_nonneg (by positivity) hS₁) (pow_le_one₀ hf.le hF)).trans
        (mul_le_mul_of_nonneg_left hS₁le (by positivity))
    have hB : W * (m : ℝ) * f ^ (m - 1) * S₂ ≤ W * (m : ℝ) * S := by
      refine mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hf.le hF))
        (hS₂le.trans hS₁le) hS₂ (by positivity)
    have hD : eshelbyWeightedConfocalClippedDerivative a x m s =
        -((W / 2) * S₁ * f ^ m) + W * (m : ℝ) * f ^ (m - 1) * S₂ := by
      unfold eshelbyWeightedConfocalClippedDerivative
      rw [if_pos hf, (eshelby_weighted_confocal_parameter_derivative a x ha m s hs).deriv]
      ring
    rw [hD]
    calc
      _ ≤ ‖-((W / 2) * S₁ * f ^ m)‖ + ‖W * (m : ℝ) * f ^ (m - 1) * S₂‖ := norm_add_le _ _
      _ ≤ (W / 2) * S + W * (m : ℝ) * S := by
        rw [norm_neg, Real.norm_of_nonneg hA0, Real.norm_of_nonneg hB0]
        exact add_le_add hA hB
      _ = _ := by change _ = ((m : ℝ) + 1 / 2) * S * W; ring
  · unfold eshelbyWeightedConfocalClippedDerivative
    rw [if_neg hf, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hS) hW

private theorem weighted_tail_weight_zero (a : Cartesian) (ha : ∀ i, 0 < a i) :
    eshelbyConfocalWeight a 0 = 1 := by
  unfold eshelbyConfocalWeight
  apply Finset.prod_eq_one
  intro i _
  rw [add_zero, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, abs_of_pos (ha i), mul_inv_cancel₀ (ha i).ne']

private theorem weighted_tail_weight_tendsto (a : Cartesian) :
    Tendsto (eshelbyConfocalWeight a) atTop (𝓝 0) := by
  have h (i : Fin 3) : Tendsto (fun s : ℝ => a i * (a i ^ 2 + s) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hShift : Tendsto (fun s : ℝ => a i ^ 2 + s) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa [Function.comp_def] using
      (((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp hShift).const_mul (a i))
  have hProd : Tendsto (eshelbyConfocalWeight a) atTop (𝓝 (∏ _ : Fin 3, (0 : ℝ))) :=
    tendsto_finsetProd Finset.univ (fun i _ => h i)
  simpa only [Fin.prod_univ_three, mul_zero] using hProd

/-- Parameter integration gives the negative clipped polynomial density. -/
theorem eshelby_weighted_confocal_tail_source (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m) :
    let J := eshelbyWeightedConfocalClippedDerivative a x m
    IntegrableOn J (Ioi 0) ∧
      (∫ s in Ioi 0, J s) = -(max 0 (eshelbyConfocalDeficit a x 0) ^ m) := by
  let l := eshelbyExteriorConfocalParameter a x
  let J := eshelbyWeightedConfocalClippedDerivative a x m
  let P := fun s => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ m
  let C := ((m : ℝ) + 1 / 2) * ∑ i, (a i ^ 2)⁻¹
  have hl := weighted_tail_cutoff_nonneg a x ha
  have hJMeas : Measurable J := by
    unfold J eshelbyWeightedConfocalClippedDerivative
    have hF : Measurable (eshelbyConfocalDeficit a x) := by
      unfold eshelbyConfocalDeficit eshelbyConfocalLevel
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hF) (measurable_deriv _) measurable_const
  have hJInt : IntegrableOn J (Ioi 0) := by
    refine ((weighted_tail_weight_integrable a ha).const_mul C).mono' hJMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact eshelby_weighted_confocal_clipped_derivative_bound a x ha m s hs.le
  have hDef (s : ℝ) (hs : l < s) : J s = deriv P s :=
    if_pos ((weighted_tail_support a x ha (hl.trans_lt hs)).mpr hs)
  have hDPInt : IntegrableOn (deriv P) (Ioi l) := by
    refine (hJInt.mono_set (Ioi_subset_Ioi_iff.mpr hl)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hDef s hs
  have hLim : Tendsto P atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (weighted_tail_weight_tendsto a) ?_ ?_
    · filter_upwards [eventually_gt_atTop l] with s hs
      have hp := (weighted_tail_support a x ha (hl.trans_lt hs)).mpr hs
      exact mul_nonneg (weighted_tail_weight_nonneg a (hl.trans hs.le) ha) (pow_nonneg hp.le _)
    · filter_upwards [eventually_gt_atTop l] with s hs
      have hs0 : 0 ≤ s := hl.trans hs.le
      have hp := (weighted_tail_support a x ha (hl.trans_lt hs)).mpr hs
      exact mul_le_of_le_one_right (weighted_tail_weight_nonneg a hs0 ha)
        (pow_le_one₀ hp.le (weighted_tail_deficit_le_one a x hs0))
  have hDer (s : ℝ) (hs : s ∈ Ici l) : HasDerivAt P (deriv P s) s := by
    have h := eshelby_weighted_confocal_parameter_derivative a x ha m s (hl.trans hs)
    rw [h.deriv]
    exact h
  have hLower : P l = max 0 (eshelbyConfocalDeficit a x 0) ^ m := by
    by_cases hx : eshelbyConfocalLevel a x 0 ≤ 1
    · have h0 : l = 0 := (eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx).1
      unfold P
      have hPos : 0 ≤ eshelbyConfocalDeficit a x 0 := sub_nonneg.mpr hx
      rw [h0, weighted_tail_weight_zero a ha, one_mul, max_eq_right hPos]
    · have hRoot := (eshelby_exterior_confocal_parameter_unique a x ha (lt_of_not_ge hx)).2.1
      unfold P eshelbyConfocalDeficit
      rw [show eshelbyConfocalLevel a x l = 1 from hRoot, sub_self, zero_pow hm.ne', mul_zero,
        max_eq_left (sub_nonpos.mpr (not_lt.mp fun h => hx h.le)), zero_pow hm.ne']
  refine ⟨hJInt, ?_⟩
  calc
    (∫ s in Ioi (0 : ℝ), J s) = ∫ s in Ioi (0 : ℝ), (Ioi l).indicator (deriv P) s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      have hS := weighted_tail_support a x ha (mem_Ioi.mp hs)
      by_cases h : s ∈ Ioi l
      · rw [indicator_of_mem h, hDef s h]
      · simp [J, eshelbyWeightedConfocalClippedDerivative, indicator_of_notMem h,
          not_lt.mp (fun h' => h (hS.mp h'))]
    _ = ∫ s in Ioi l, deriv P s := by
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi_iff.mpr hl)]
    _ = _ := by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hDer hDPInt hLim, zero_sub, hLower]

set_option maxHeartbeats 600000 in
/-- The actual weighted confocal potential is continuous and decays at infinity. -/
theorem eshelby_weighted_confocal_regular (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (m : ℕ) :
    Continuous (fun x => eshelbyWeightedConfocalPotential a x m) ∧
      Tendsto (fun x => eshelbyWeightedConfocalPotential a x m) (cocompact (Fin 3 → ℝ)) (𝓝 0) := by
  let K (x : Cartesian) (s : ℝ) := eshelbyConfocalWeight a s * max 0 (eshelbyConfocalDeficit a x s) ^ (m + 1)
  let c := (4 * ((m : ℝ) + 1))⁻¹
  have hC : 0 ≤ c := by unfold c; positivity
  have hEq (x : Cartesian) := (eshelby_weighted_confocal_clipped_representation a x ha m).2
  have hCont : Continuous (fun x => ∫ s in Ioi (0 : ℝ), K x s) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine tendsto_integral_filter_of_dominated_convergence (eshelbyConfocalWeight a)
      (Eventually.of_forall fun y => (weighted_tail_clipped_kernel_measurable a y m).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_) (weighted_tail_weight_integrable a ha) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact weighted_tail_clipped_kernel_bound a y ha m hs.le
    · filter_upwards with s
      have hDeficit : Continuous (fun y : Cartesian => eshelbyConfocalDeficit a y s) := by
        unfold eshelbyConfocalDeficit eshelbyConfocalLevel
        apply continuous_const.sub
        exact (continuous_finsetSum Finset.univ
          (f := fun (i : Fin 3) (y : Cartesian) => y i ^ 2 / (a i ^ 2 + s)) fun i _ => by
            have hEval : Continuous (fun y : Cartesian => y i) := continuous_apply i
            exact (hEval.pow 2).div_const (a i ^ 2 + s))
      have hK : Continuous (fun y => K y s) := by
        unfold K
        exact continuous_const.mul ((continuous_const.max hDeficit).pow (m + 1))
      exact hK.continuousAt
  refine ⟨?_, ?_⟩
  · simp_rw [hEq]
    exact continuous_const.mul hCont
  have hPhi (x : Cartesian) : eshelbyWeightedConfocalPotential a x 0 = eshelbyEllipsoidConfocalPotential a x := by
    unfold eshelbyWeightedConfocalPotential eshelbyFixedWeightedConfocalPotential eshelbyEllipsoidConfocalPotential
    norm_num [eshelbyConfocalDeficit]
  have hNonneg (x : Cartesian) : 0 ≤ eshelbyWeightedConfocalPotential a x m := by
    rw [hEq x]
    refine mul_nonneg hC (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_)
    exact mul_nonneg (weighted_tail_weight_nonneg a hs.le ha) (pow_nonneg (le_max_left _ _) _)
  have hBound (x : Cartesian) : eshelbyWeightedConfocalPotential a x m ≤ eshelbyEllipsoidConfocalPotential a x := by
    rw [← hPhi x, hEq x, (eshelby_weighted_confocal_clipped_representation a x ha 0).2]
    refine mul_le_mul ?_ ?_ ?_ (by norm_num)
    · simpa only [one_div, Nat.cast_zero] using (one_div_le_one_div_of_le (by norm_num : 0 < (4 : ℝ) * (0 + 1))
        (by linarith [Nat.cast_nonneg (α := ℝ) m] : (4 : ℝ) * (0 + 1) ≤ 4 * ((m : ℝ) + 1)))
    · apply setIntegral_mono_on (eshelby_weighted_confocal_clipped_representation a x ha m).1
        (eshelby_weighted_confocal_clipped_representation a x ha 0).1 measurableSet_Ioi
      intro s hs
      refine mul_le_mul_of_nonneg_left ?_ (weighted_tail_weight_nonneg a hs.le ha)
      rw [pow_succ, pow_one]
      have h0 : 0 ≤ max 0 (eshelbyConfocalDeficit a x s) := le_max_left _ _
      have h1 : max 0 (eshelbyConfocalDeficit a x s) ≤ 1 := max_le zero_le_one (weighted_tail_deficit_le_one a x hs.le)
      exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)
    · exact setIntegral_nonneg measurableSet_Ioi fun s hs =>
        mul_nonneg (weighted_tail_weight_nonneg a hs.le ha) (pow_nonneg (le_max_left _ _) _)
  have hNorm : Tendsto (fun x : Cartesian => ‖x‖) (cocompact Cartesian) atTop := tendsto_norm_cocompact_atTop
  have hRad : Tendsto (fun x : Cartesian => Real.sqrt (∑ i, x i ^ 2)) (cocompact Cartesian) atTop := by
    refine tendsto_atTop_mono (fun x => ?_) hNorm
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hRatio := (eshelby_ellipsoid_confocal_far_coefficient a ha).div_atTop hRad
  have hPhiLimit : Tendsto (eshelbyEllipsoidConfocalPotential a) (cocompact Cartesian) (𝓝 0) := by
    apply hRatio.congr'
    filter_upwards [hRad.eventually_gt_atTop 0] with x hx
    exact mul_div_cancel_left₀ _ hx.ne'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPhiLimit
    (Eventually.of_forall hNonneg) (Eventually.of_forall hBound)

end Coelestis.Elasticity
