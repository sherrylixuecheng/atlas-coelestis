import Coelestis.Elasticity.EshelbyEllipsoidPotentialGradient
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# EA-80 · Far field of the triaxial ellipsoid confocal potential

All three semiaxes are positive. For an exterior point, the actual
cutoff is the positive root of the confocal unit-level equation.
Writing the level deficit as a weighted sum of reciprocals above that
root gives two elementary integrable bounds. The root is within a fixed
squared-semiaxis bound of the squared Euclidean radius. The normalized
potential therefore has leading coefficient one third of the semiaxis
product, uniformly in the direction of escape. This concerns the
confocal integral of EA-76. Volume identification and the elastic
transmission problem are outside its scope. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.Elasticity

private theorem far_axis_le_sum (a : Fin 3 → ℝ) (i : Fin 3) :
    a i ^ 2 ≤ ∑ j, a j ^ 2 :=
  Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem far_axis_sum_pos (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    0 < ∑ i, a i ^ 2 :=
  (sq_pos_of_pos (ha 0)).trans_le (far_axis_le_sum a 0)

private theorem far_level_deficit (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : t < s) (hroot : eshelbyConfocalLevel a x t = 1) :
    let B := ∑ i, a i ^ 2
    (s - t) / (s + B) ≤ 1 - eshelbyConfocalLevel a x s ∧
      1 - eshelbyConfocalLevel a x s ≤ (s - t) / s := by
  dsimp only
  let B := ∑ i, a i ^ 2
  let w (i : Fin 3) := x i ^ 2 / (a i ^ 2 + t)
  have hs0 := ht.trans_lt hs
  have hw : ∑ i, w i = 1 := hroot
  have hw0 (i : Fin 3) : 0 ≤ w i := div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) ht)
  have hSB : 0 < s + B := add_pos hs0 (far_axis_sum_pos a ha)
  have hIdentity : 1 - eshelbyConfocalLevel a x s = (s - t) * ∑ i, w i / (a i ^ 2 + s) := by
    rw [← hw, eshelbyConfocalLevel, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    field_simp [show a i ^ 2 + t ≠ 0 from (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha i)) ht).ne',
      show a i ^ 2 + s ≠ 0 from (add_pos_of_nonneg_of_pos (sq_nonneg _) hs0).ne']
    ring
  rw [hIdentity, div_eq_mul_inv, div_eq_mul_inv]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.le)
    rw [← one_div, ← hw, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (hw0 i)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hs0)
      (by linarith [far_axis_le_sum a i]))
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.le)
    rw [← one_div, ← hw, Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (hw0 i) hs0
      (by linarith [sq_nonneg (a i)]))

private theorem far_weight_bounds (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) {s : ℝ} (hs : 0 < s) :
    let A := ∏ i, a i
    let B := ∑ i, a i ^ 2
    A * (s + B) ^ (-(3 / 2 : ℝ)) ≤ eshelbyConfocalWeight a s ∧
      eshelbyConfocalWeight a s ≤ A * s ^ (-(3 / 2 : ℝ)) := by
  dsimp only
  let B := ∑ i, a i ^ 2
  have hSB : 0 < s + B := add_pos hs (far_axis_sum_pos a ha)
  have hPos (i : Fin 3) : 0 < a i ^ 2 + s := add_pos_of_nonneg_of_pos (sq_nonneg _) hs
  have hConst (u : ℝ) (hu : 0 < u) :
      (∏ i : Fin 3, a i * u ^ (-(1 / 2 : ℝ))) = (∏ i, a i) * u ^ (-(3 / 2 : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast hu.le]
    norm_num
  unfold eshelbyConfocalWeight
  rw [← hConst (s + B) hSB, ← hConst s hs]
  constructor
  · apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (ha i).le (Real.rpow_nonneg hSB.le _))
    intro i _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hPos i)
      (by linarith [far_axis_le_sum a i]) (by norm_num)) (ha i).le
  · apply Finset.prod_le_prod₀ (fun i _ => mul_nonneg (ha i).le (Real.rpow_nonneg (hPos i).le _))
    intro i _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs
      (by linarith [sq_nonneg (a i)]) (by norm_num)) (ha i).le

private noncomputable def farModel (t b s : ℝ) : ℝ :=
  (s - t) * (s + b) ^ (-(5 / 2 : ℝ))

private theorem far_model_integral {t b : ℝ} (htb : 0 < t + b) :
    IntegrableOn (farModel t b) (Ioi t) ∧
      (∫ s in Ioi t, farModel t b s) = (4 / 3 : ℝ) / Real.sqrt (t + b) := by
  have hsplit : EqOn (farModel t b)
      (fun s => (s + b) ^ (-(3 / 2 : ℝ)) - (t + b) * (s + b) ^ (-(5 / 2 : ℝ))) (Ioi t) := by
    intro s hs
    have hsb : 0 < s + b := by
      have hst : t < s := hs
      linarith
    have hid : (s + b) ^ (-(5 / 2 : ℝ)) * (s + b) = (s + b) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add_one hsb.ne']
      norm_num
    dsimp [farModel]
    rw [← hid]
    ring
  have hT : -b < t := by linarith
  have h3 := integrableOn_add_rpow_Ioi_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) hT
  have h5 := integrableOn_add_rpow_Ioi_of_lt (a := -(5 / 2 : ℝ)) (by norm_num) hT
  refine ⟨(h3.sub (h5.const_mul (t + b))).congr_fun hsplit.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub h3 (h5.const_mul (t + b)),
    integral_const_mul]
  have hShift (p : ℝ) :
      (∫ s in Ioi t, (s + b) ^ p) = ∫ s in Ioi (t + b), s ^ p := by
    have hEmb : MeasurableEmbedding fun s : ℝ => s + b :=
      (Homeomorph.addRight b).isClosedEmbedding.measurableEmbedding
    have hPre : (fun s : ℝ => s + b) ⁻¹' Ioi (t + b) = Ioi t := by
      ext s
      simp only [mem_preimage, mem_Ioi, add_lt_add_iff_right]
    rw [← hPre, ← hEmb.setIntegral_map (fun s : ℝ => s ^ p) (Ioi (t + b)),
      map_add_right_eq_self]
  rw [hShift, hShift, integral_Ioi_rpow_of_lt (by norm_num) htb,
    integral_Ioi_rpow_of_lt (by norm_num) htb]
  norm_num
  have hid : (t + b) ^ (-(3 / 2 : ℝ)) * (t + b) = (t + b) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add_one htb.ne']
    norm_num
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv (4 / 3 : ℝ), ← Real.rpow_neg htb.le (1 / 2 : ℝ)]
  rw [← hid]
  ring

private theorem far_model_div (t b s : ℝ) (hsb : 0 < s + b) :
    (s + b) ^ (-(3 / 2 : ℝ)) * ((s - t) / (s + b)) = farModel t b s := by
  have hpow : (s + b) ^ (-(3 / 2 : ℝ)) * (s + b)⁻¹ = (s + b) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hsb]
    norm_num
  rw [farModel, ← hpow]
  ring

/-- Two-sided exterior bounds at the actual positive confocal cutoff. -/
theorem eshelby_exterior_confocal_far_bounds (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : 1 < eshelbyConfocalLevel a x 0) :
    let t := eshelbyExteriorConfocalParameter a x
    let B := ∑ i, a i ^ 2
    let C := (∏ i, a i) / 3
    C / Real.sqrt (t + B) ≤ eshelbyEllipsoidConfocalPotential a x ∧
      eshelbyEllipsoidConfocalPotential a x ≤ C / Real.sqrt t := by
  let t := eshelbyExteriorConfocalParameter a x
  let B := ∑ i, a i ^ 2
  let A := ∏ i, a i
  let f (s : ℝ) := eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s)
  have hA : 0 < A := Finset.prod_pos (fun i _ => ha i)
  have hB := far_axis_sum_pos a ha
  obtain ⟨ht, htRoot, _⟩ := eshelby_exterior_confocal_parameter_unique a x ha hx
  have hlow := far_model_integral (add_pos ht hB)
  have hhigh := far_model_integral (b := 0) (by simpa using ht)
  have hMeas : Measurable f := by
    simp only [f, eshelbyConfocalWeight, eshelbyConfocalLevel, Fin.prod_univ_three, Fin.sum_univ_three]
    fun_prop
  have hpoint (s : ℝ) (hs : s ∈ Ioi t) :
      A * farModel t B s ≤ f s ∧ f s ≤ A * farModel t 0 s := by
    have hs0 := ht.trans hs
    have hSB := add_pos hs0 hB
    obtain ⟨hdlo, hdhi⟩ := far_level_deficit a x ha ht.le hs htRoot
    obtain ⟨hwlo, hwhi⟩ := far_weight_bounds a ha hs0
    have hd0 := (div_nonneg (sub_nonneg.mpr hs.le) hSB.le).trans hdlo
    have hw0 : 0 ≤ eshelbyConfocalWeight a s := by
      apply (mul_nonneg hA.le (Real.rpow_nonneg hSB.le _)).trans hwlo
    constructor
    · have h := mul_le_mul hwlo hdlo (div_nonneg (sub_nonneg.mpr hs.le) hSB.le) hw0
      rw [mul_assoc, far_model_div t B s hSB] at h
      exact h
    · have h := mul_le_mul hwhi hdhi hd0 (mul_nonneg hA.le (Real.rpow_nonneg hs0.le _))
      rw [mul_assoc] at h
      have hm := far_model_div t 0 s (by simpa using hs0)
      rw [add_zero] at hm
      exact h.trans_eq (congrArg (A * ·) hm)
  have hf : IntegrableOn f (Ioi t) := by
    refine (hhigh.1.const_mul A).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))] with s hs
    have hn : 0 ≤ A * farModel t B s := by
      unfold farModel
      exact mul_nonneg hA.le (mul_nonneg (sub_nonneg.mpr hs.le)
        (Real.rpow_nonneg (add_pos (ht.trans hs) hB).le _))
    rw [Real.norm_eq_abs, abs_of_nonneg (hn.trans (hpoint s hs).1)]
    exact (hpoint s hs).2
  have hlo := integral_mono_ae (hlow.1.const_mul A) hf <|
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))).mono (fun s hs => (hpoint s hs).1)
  have hhi := integral_mono_ae hf (hhigh.1.const_mul A) <|
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := t))).mono (fun s hs => (hpoint s hs).2)
  change A / 3 / Real.sqrt (t + B) ≤ (1 / 4 : ℝ) * (∫ s in Ioi t, f s) ∧
    (1 / 4 : ℝ) * (∫ s in Ioi t, f s) ≤ A / 3 / Real.sqrt t
  rw [integral_const_mul, hlow.2] at hlo
  rw [integral_const_mul, hhigh.2, add_zero] at hhi
  constructor
  · convert mul_le_mul_of_nonneg_left hlo (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
    ring
  · convert mul_le_mul_of_nonneg_left hhi (by norm_num : (0 : ℝ) ≤ 1 / 4) using 1
    ring

private theorem far_radius_bounds_cutoff (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (hx : (∑ i, a i ^ 2) < ∑ i, x i ^ 2) :
    let t := eshelbyExteriorConfocalParameter a x
    let B := ∑ i, a i ^ 2
    let R := ∑ i, x i ^ 2
    1 < eshelbyConfocalLevel a x 0 ∧ R - B ≤ t ∧ t ≤ R := by
  dsimp only
  let B := ∑ i, a i ^ 2
  let R := ∑ i, x i ^ 2
  let t := eshelbyExteriorConfocalParameter a x
  have hB := far_axis_sum_pos a ha
  have hExt : 1 < eshelbyConfocalLevel a x 0 := by
    have hLe : R / B ≤ eshelbyConfocalLevel a x 0 := by
      unfold R eshelbyConfocalLevel
      rw [Finset.sum_div]
      exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (sq_nonneg _)
        (by simpa using sq_pos_of_pos (ha i)) (by simpa using far_axis_le_sum a i))
    exact ((lt_div_iff₀ hB).mpr (by simpa using hx)).trans_le hLe
  obtain ⟨ht, hroot, _⟩ := eshelby_exterior_confocal_parameter_unique a x ha hExt
  have hl : R / (t + B) ≤ 1 := by
    rw [← hroot, eshelbyConfocalLevel]
    unfold R
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) ht) (by linarith [far_axis_le_sum a i]))
  have hh : 1 ≤ R / t := by
    rw [← hroot, eshelbyConfocalLevel]
    unfold R
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) ht
      (by linarith [sq_nonneg (a i)]))
  refine ⟨hExt, ?_, ?_⟩
  · have h := (div_le_iff₀ (add_pos ht hB)).mp hl
    linarith
  · simpa using (le_div_iff₀ ht).mp hh

private theorem far_radius_sq_tendsto :
    Tendsto (fun x : Fin 3 → ℝ => ∑ i, x i ^ 2) (cocompact (Fin 3 → ℝ)) atTop := by
  have hS : Tendsto (fun x : Fin 3 → ℝ => Real.sqrt (∑ i, x i ^ 2)) (cocompact (Fin 3 → ℝ))
      atTop := by
    apply tendsto_atTop_mono _ tendsto_norm_cocompact_atTop
    intro x
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact far_axis_le_sum x i
  have h := (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp hS
  convert h using 1
  funext x
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))).symm

private theorem far_sqrt_ratio_tendsto (b : ℝ) :
    Tendsto (fun r : ℝ => Real.sqrt (r / (r + b))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun r : ℝ => 1 + b * r⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b)
  have h1 : Tendsto (fun r : ℝ => ((1 + b * r⁻¹)⁻¹)) atTop (𝓝 1) := by
    simpa using h0.inv₀ (by norm_num)
  have h2 : Tendsto (fun r : ℝ => Real.sqrt ((1 + b * r⁻¹)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one] using h1.sqrt
  apply h2.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change Real.sqrt ((1 + b * r⁻¹)⁻¹) = Real.sqrt (r / (r + b))
  congr 1
  have hi : 1 + b * r⁻¹ = (r + b) / r := by field_simp [hr.ne']
  rw [hi, inv_div]

/-- The confocal integral has the same normalized inverse-radius coefficient in every direction. -/
theorem eshelby_ellipsoid_confocal_far_coefficient (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    Tendsto (fun x : Fin 3 → ℝ =>
      Real.sqrt (∑ i, x i ^ 2) * eshelbyEllipsoidConfocalPotential a x)
      (cocompact (Fin 3 → ℝ)) (𝓝 ((∏ i, a i) / 3)) := by
  let B := ∑ i, a i ^ 2
  let C := (∏ i, a i) / 3
  let R (x : Fin 3 → ℝ) := ∑ i, x i ^ 2
  have hC : 0 ≤ C := by
    exact div_nonneg (Finset.prod_nonneg fun i _ => (ha i).le) (by norm_num)
  have hB := far_axis_sum_pos a ha
  have hl : Tendsto (fun x => C * Real.sqrt (R x / (R x + B))) (cocompact (Fin 3 → ℝ)) (𝓝 C) := by
    simpa using ((far_sqrt_ratio_tendsto B).comp far_radius_sq_tendsto).const_mul C
  have hh : Tendsto (fun x => C * Real.sqrt (R x / (R x - B))) (cocompact (Fin 3 → ℝ)) (𝓝 C) := by
    simpa [sub_eq_add_neg] using ((far_sqrt_ratio_tendsto (-B)).comp far_radius_sq_tendsto).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  all_goals
    filter_upwards [far_radius_sq_tendsto.eventually (eventually_gt_atTop B)] with x hx
    change B < R x at hx
    have hR : 0 < R x := hB.trans hx
    obtain ⟨hExt, hcutLo, hcutHi⟩ := far_radius_bounds_cutoff a x ha hx
    obtain ⟨hlo, hhi⟩ := eshelby_exterior_confocal_far_bounds a x ha hExt
    let t := eshelbyExteriorConfocalParameter a x
    have ht := (eshelby_exterior_confocal_parameter_unique a x ha hExt).1
    have hlow : C / Real.sqrt (R x + B) ≤ eshelbyEllipsoidConfocalPotential a x :=
      (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 (add_pos ht hB))
        (Real.sqrt_le_sqrt (add_le_add_left hcutHi B))).trans hlo
    have hhigh : eshelbyEllipsoidConfocalPotential a x ≤ C / Real.sqrt (R x - B) :=
      hhi.trans (div_le_div_of_nonneg_left hC (Real.sqrt_pos.2 (sub_pos.2 hx))
        (Real.sqrt_le_sqrt hcutLo))
  · rw [Real.sqrt_div hR.le]
    convert mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg (R x)) using 1
    ring
  · rw [Real.sqrt_div hR.le]
    convert mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg (R x)) using 1
    ring

end Coelestis.Elasticity
