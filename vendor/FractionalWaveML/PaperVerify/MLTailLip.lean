import PaperVerify.MLTailDeriv
import PaperVerify.MLTailNum

/-! # prop:tail, Step 3 (continued): Lipschitz bounds

* `log_lip`: `|Log(1+a) - Log(1+b)| ≤ |a-b|/(1-r)` for `|a|,|b| ≤ r < 1`;
* `delta_lip_alpha`, `delta_lip_x`: mean value theorem for `δ` in `α` and in `x`;
* `X_lip_e`, `X_lip_Q`: Lipschitz bounds for `x = X ε Q`. -/

open Complex Real Set Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma log_lip {a b : ℂ} {r : ℝ} (hr : r < 1) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖Complex.log (1 + a) - Complex.log (1 + b)‖ ≤ ‖a - b‖ / (1 - r) := by
  have hs : Convex ℝ (Metric.closedBall (0:ℂ) r) := convex_closedBall 0 r
  have hmem : ∀ w ∈ Metric.closedBall (0:ℂ) r, 1 + w ∈ slitPlane := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have := Complex.abs_re_le_norm w
    rw [Complex.add_re, Complex.one_re]
    have := neg_abs_le w.re
    linarith
  have hd : ∀ w ∈ Metric.closedBall (0:ℂ) r,
      HasDerivWithinAt (fun w => Complex.log (1 + w)) (1 / (1 + w)) (Metric.closedBall 0 r) w := by
    intro w hw
    have h1 : HasDerivAt (fun w : ℂ => 1 + w) 1 w := by
      simpa using (hasDerivAt_id w).const_add 1
    exact (h1.clog (hmem w hw)).hasDerivWithinAt
  have hbd : ∀ w ∈ Metric.closedBall (0:ℂ) r, ‖(1 : ℂ) / (1 + w)‖ ≤ 1 / (1 - r) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have h1 : 1 - r ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by linarith) h1
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact hb)
    (by rw [Metric.mem_closedBall, dist_zero_right]; exact ha)
  calc _ ≤ 1 / (1 - r) * ‖a - b‖ := this
    _ = _ := by ring

/-- mean value theorem for `δ` in `α` (fixed `x ≥ 100`). -/
theorem delta_lip_alpha {x el α₁ α₂ : ℝ} (hx : 100 ≤ x) (hel : 0 < el)
    (h1 : α₁ ∈ Icc (0.99 : ℝ) (1 - el)) (h2 : α₂ ∈ Icc (0.99 : ℝ) (1 - el)) :
    ‖delta α₁ x - delta α₂ x‖ ≤ 500 / (el * x) * |α₁ - α₂| := by
  have hx0 : 0 < x := by linarith
  have hd : ∀ α ∈ Icc (0.99 : ℝ) (1 - el),
      HasDerivWithinAt (fun α => delta α x) (dda α x) (Icc 0.99 (1 - el)) α := fun α hα =>
    (hasDerivAt_delta_a (by linarith [hα.1]) (by linarith [hα.2]) hx0).hasDerivWithinAt
  have hbd : ∀ α ∈ Icc (0.99 : ℝ) (1 - el), ‖dda α x‖ ≤ 500 / (el * x) := by
    intro α hα
    refine (norm_dda_le hα.1 (by linarith [hα.2]) hx).trans ?_
    gcongr; linarith [hα.2]
  have := (convex_Icc (0.99 : ℝ) (1 - el)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd h2 h1
  rwa [Real.norm_eq_abs] at this

/-- mean value theorem for `δ` in `x` (`x ≥ xl ≥ 100`). -/
theorem delta_lip_x {α el xl x₁ x₂ : ℝ} (hxl : 100 ≤ xl) (hel : 0 < el)
    (hα : α ∈ Icc (0.99 : ℝ) (1 - el)) (h1 : xl ≤ x₁) (h2 : xl ≤ x₂) :
    ‖delta α x₁ - delta α x₂‖ ≤ 40 / (el * xl ^ 2) * |x₁ - x₂| := by
  have hd : ∀ x ∈ Ici xl, HasDerivWithinAt (fun x => delta α x) (ddx α x) (Ici xl) x :=
    fun x hx => (hasDerivAt_delta_x (by linarith [hα.1]) (by linarith [hα.2])
      (by linarith [show xl ≤ x from hx])).hasDerivWithinAt
  have hbd : ∀ x ∈ Ici xl, ‖ddx α x‖ ≤ 40 / (el * xl ^ 2) := by
    intro x hx
    have hx' : xl ≤ x := hx
    refine (norm_ddx_le hα.1 (by linarith [hα.2]) (by linarith)).trans ?_
    gcongr <;> linarith [hα.2]
  have := (convex_Ici xl).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (show x₂ ∈ Ici xl from h2) (show x₁ ∈ Ici xl from h1)
  rwa [Real.norm_eq_abs] at this

/-! ### `x = X ε Q` -/

lemma hasDerivAt_X_e {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 0 < Q) :
    HasDerivAt (fun e => X e Q)
      ((0 * Real.cos (gam e) - Q * (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)))) /
          Real.cos (gam e) ^ 2 * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1) +
        (0 - 1) * (Q / Real.cos (gam e)) ^ (1 - e) * Real.log (Q / Real.cos (gam e))) e := by
  have hc := cos_gam_ge he0.le he
  have hgd : HasDerivAt gam (π / (2 * (1 - e) ^ 2)) e := hasDerivAt_gam (by linarith)
  have hcd : HasDerivAt (fun e => Real.cos (gam e)) (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2))) e :=
    HasDerivAt.comp (h₂ := Real.cos) e (Real.hasDerivAt_cos (gam e)) hgd
  have hqd := (hasDerivAt_const e Q).div hcd (by linarith : Real.cos (gam e) ≠ 0)
  have hgd2 : HasDerivAt (fun e : ℝ => 1 - e) (0 - 1) e := (hasDerivAt_const e 1).sub (hasDerivAt_id e)
  exact hqd.rpow hgd2 (div_pos hQ (by linarith))

/-- `|∂_ε x| ≤ 1.0003 Q (0.03 + log(1.0003 Q))`. -/
lemma abs_deriv_X_e_le {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hQ : 1 ≤ Q) :
    |(0 * Real.cos (gam e) - Q * (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)))) /
          Real.cos (gam e) ^ 2 * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1) +
        (0 - 1) * (Q / Real.cos (gam e)) ^ (1 - e) * Real.log (Q / Real.cos (gam e))| ≤
      1.0003 * Q * (0.03 + Real.log (1.0003 * Q)) := by
  have hc := cos_gam_ge he0.le he
  have hc1 := Real.cos_le_one (gam e)
  have hg0 := gam_nonneg he0.le he
  have hg1 := gam_le he0.le he
  have hs0 : 0 ≤ Real.sin (gam e) := Real.sin_nonneg_of_nonneg_of_le_pi hg0 (by
    have := Real.pi_gt_three; linarith)
  have hs1 : Real.sin (gam e) ≤ 0.015871 := by have := Real.sin_le hg0; linarith
  have hQ0 : 0 < Q := by linarith
  set f := Q / Real.cos (gam e) with hf
  have hf1 : 1 ≤ f := by rw [hf, le_div_iff₀ (by linarith)]; nlinarith
  have hfu : f ≤ 1.0003 * Q := by rw [hf, div_le_iff₀ (by linarith)]; nlinarith
  have hp1 : f ^ (1 - e - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hf1 (by linarith)
  have hp10 : 0 ≤ f ^ (1 - e - 1) := Real.rpow_nonneg (by linarith) _
  have hp2 : f ^ (1 - e) ≤ 1.0003 * Q := by
    calc f ^ (1 - e) ≤ f ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hf1 (by linarith)
      _ = f := Real.rpow_one f
      _ ≤ _ := hfu
  have hp20 : 0 ≤ f ^ (1 - e) := Real.rpow_nonneg (by linarith) _
  have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1
  have hlog : Real.log f ≤ Real.log (1.0003 * Q) := Real.log_le_log (by linarith) hfu
  have hgp : π / (2 * (1 - e) ^ 2) ≤ 1.61 := by
    rw [div_le_iff₀ (by nlinarith)]; have := Real.pi_lt_d2; nlinarith
  have hgp0 : 0 ≤ π / (2 * (1 - e) ^ 2) := by positivity
  -- first term
  have t1 : |(0 * Real.cos (gam e) - Q * (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)))) /
      Real.cos (gam e) ^ 2 * (1 - e) * f ^ (1 - e - 1)| ≤ 0.03 * Q := by
    have e1 : (0 * Real.cos (gam e) - Q * (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)))) /
        Real.cos (gam e) ^ 2 * (1 - e) * f ^ (1 - e - 1) =
        Q * (Real.sin (gam e) * (π / (2 * (1 - e) ^ 2))) / Real.cos (gam e) ^ 2 * (1 - e) *
          f ^ (1 - e - 1) := by ring
    have hsg : Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)) ≤ 0.015871 * 1.61 :=
      mul_le_mul hs1 hgp hgp0 (by norm_num)
    have hsg0 : 0 ≤ Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)) := mul_nonneg hs0 hgp0
    have hc2 : 0.9996 ≤ Real.cos (gam e) ^ 2 := by nlinarith
    have hA : Q * (Real.sin (gam e) * (π / (2 * (1 - e) ^ 2))) / Real.cos (gam e) ^ 2 ≤ 0.03 * Q := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hsg hQ0.le, mul_le_mul_of_nonneg_left hc2 hQ0.le]
    have hA0 : 0 ≤ Q * (Real.sin (gam e) * (π / (2 * (1 - e) ^ 2))) / Real.cos (gam e) ^ 2 :=
      div_nonneg (mul_nonneg hQ0.le hsg0) (sq_nonneg _)
    have hB : (1 - e) * f ^ (1 - e - 1) ≤ 1 := by nlinarith
    have hB0 : 0 ≤ (1 - e) * f ^ (1 - e - 1) := mul_nonneg (by linarith) hp10
    rw [e1, mul_assoc, abs_of_nonneg (mul_nonneg hA0 hB0)]
    nlinarith [mul_le_mul_of_nonneg_left hB hA0]
  have t2 : |(0 - 1) * f ^ (1 - e) * Real.log f| ≤ 1.0003 * Q * Real.log (1.0003 * Q) := by
    rw [show (0 - 1) * f ^ (1 - e) * Real.log f = -(f ^ (1 - e) * Real.log f) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul hp2 hlog hlog0 (by positivity)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 0.03 * Q + 1.0003 * Q * Real.log (1.0003 * Q) := add_le_add t1 t2
    _ ≤ _ := by nlinarith

/-- the `ε`-derivative of `x`. -/
noncomputable def dXe (e Q : ℝ) : ℝ :=
  (0 * Real.cos (gam e) - Q * (-Real.sin (gam e) * (π / (2 * (1 - e) ^ 2)))) /
      Real.cos (gam e) ^ 2 * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1) +
    (0 - 1) * (Q / Real.cos (gam e)) ^ (1 - e) * Real.log (Q / Real.cos (gam e))

/-- `x` is Lipschitz in `ε`. -/
theorem X_lip_e {a₁ a₂ Q e₁ e₂ : ℝ} (ha1 : 0 < a₁) (ha2 : a₂ ≤ 0.01) (hQ : 1 ≤ Q)
    (h1 : e₁ ∈ Icc a₁ a₂) (h2 : e₂ ∈ Icc a₁ a₂) :
    |X e₁ Q - X e₂ Q| ≤ 1.0003 * Q * (0.03 + Real.log (1.0003 * Q)) * |e₁ - e₂| := by
  have hd : ∀ e ∈ Icc a₁ a₂, HasDerivWithinAt (fun e => X e Q) (dXe e Q) (Icc a₁ a₂) e :=
    fun e he => (hasDerivAt_X_e (by linarith [he.1]) (by linarith [he.2])
      (by linarith)).hasDerivWithinAt
  have hbd : ∀ e ∈ Icc a₁ a₂, ‖dXe e Q‖ ≤ 1.0003 * Q * (0.03 + Real.log (1.0003 * Q)) :=
    fun e he => by
      rw [Real.norm_eq_abs]; exact abs_deriv_X_e_le (by linarith [he.1]) (by linarith [he.2]) hQ
  have := (convex_Icc a₁ a₂).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd h2 h1
  simpa only [Real.norm_eq_abs] using this

/-- `x` is Lipschitz in `Q`: `|∂_Q x| ≤ 1.0003`. -/
theorem X_lip_Q {e b Q₁ Q₂ : ℝ} (he0 : 0 < e) (he : e ≤ 0.01) (hb : 1 ≤ b) (h1 : b ≤ Q₁)
    (h2 : b ≤ Q₂) : |X e Q₁ - X e Q₂| ≤ 1.0003 * |Q₁ - Q₂| := by
  have hc := cos_gam_ge he0.le he
  have hc1 := Real.cos_le_one (gam e)
  have hd : ∀ Q ∈ Ici b, HasDerivWithinAt (fun Q => X e Q)
      (1 / Real.cos (gam e) * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1)) (Ici b) Q := by
    intro Q hQ
    have hQ' : b ≤ Q := hQ
    have h := ((hasDerivAt_id Q).div_const (Real.cos (gam e))).rpow_const (p := 1 - e)
      (Or.inl (div_pos (by simp only [id]; linarith) (by linarith)).ne')
    simp only [id] at h
    exact h.hasDerivWithinAt
  have hbd : ∀ Q ∈ Ici b, ‖1 / Real.cos (gam e) * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1)‖
      ≤ 1.0003 := by
    intro Q hQ
    have hQ' : b ≤ Q := hQ
    have hf1 : 1 ≤ Q / Real.cos (gam e) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hp1 : (Q / Real.cos (gam e)) ^ (1 - e - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hf1 (by linarith)
    have hp0 : 0 ≤ (Q / Real.cos (gam e)) ^ (1 - e - 1) := Real.rpow_nonneg (by linarith) _
    have hci0 : 0 ≤ 1 / Real.cos (gam e) := div_nonneg zero_le_one (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hci0 (by linarith)) hp0)]
    have hci : 1 / Real.cos (gam e) ≤ 1.0003 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    calc 1 / Real.cos (gam e) * (1 - e) * (Q / Real.cos (gam e)) ^ (1 - e - 1)
        ≤ 1.0003 * 1 * 1 :=
          mul_le_mul (mul_le_mul hci (by linarith) (by linarith) (by norm_num)) hp1 hp0
            (by norm_num)
      _ = 1.0003 := by ring
  have := (convex_Ici b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (show Q₂ ∈ Ici b from h2) (show Q₁ ∈ Ici b from h1)
  simpa only [Real.norm_eq_abs, X] using this

end PaperVerify.MLTail
