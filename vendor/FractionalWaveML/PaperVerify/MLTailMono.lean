import PaperVerify.MLTailProp
import PaperVerify.MLZeroAsym

/-! # prop:tail, Step 6: `α_{k+1} > α_k` for `k ≥ 401` -/

open Complex Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- at a zero in `S_k`, `|h| = |log|1+δ|| ≤ 2.2/Q`. -/
lemma abs_hfun_zero {k : ℕ} (hk : 401 ≤ k) {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5)
    (hS : InStrip k Q) (hz : Zc e Q) : |hfun Q e| ≤ 2.2 / Q := by
  have hq := Qk_ge hk
  obtain ⟨hmE, hmQ⟩ := zero_mem_Pi hk he0 he hS hz
  have R := rect_Pi hq
  have hx := R.hX e hmE Q hmQ
  have hxl := XL_ge hq
  have hr := rad_XL hq
  have hn := norm_dt_le R hmE hmQ
  obtain ⟨-, hM⟩ := abs_arg_le (r := 0.001) (by norm_num) (hn.trans hr)
  have h2 := (zero_char hk he0 he hS).1 hz
  have hQ0 : 2497 ≤ Q := by linarith [hmQ.1]
  have hxQ : 0.959 * Q ≤ X e Q := by unfold XL at hx; linarith [hmQ.2]
  have hd := norm_delta_le (α := 1 - e) (x := X e Q) (by linarith) (by linarith) (by linarith)
  have hdt : ‖dt e Q‖ ≤ 2.09 / Q := by
    unfold dt
    refine hd.trans ?_
    have hX0 : 0 < X e Q := by linarith
    have a : 2 / X e Q ≤ 2 / (0.959 * Q) := by gcongr
    have b : 6.48 / X e Q ^ 2 ≤ 6.48 / (0.959 * Q * 2400) := by
      gcongr
      rw [sq]; exact mul_le_mul hxQ (by linarith) (by positivity) (by linarith)
    have c : 2 / (0.959 * Q) + 6.48 / (0.959 * Q * 2400) ≤ 2.09 / Q := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith
  rw [show hfun Q e = -Mf e Q by linarith [h2.2], abs_neg]
  unfold Mf
  refine hM.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  have : 2.09 / Q ≤ 2.2 / Q * (1 - 0.001) := by
    rw [div_mul_eq_mul_div]; gcongr; norm_num
  linarith

/-- **prop:tail, Step 6**: `ε_{k+1} < ε_k`. -/
theorem tail_mono {k : ℕ} (hk : 401 ≤ k) {e Q e' Q' : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5)
    (hS : InStrip k Q) (hz : Zc e Q) (he0' : 0 < e') (he' : e' ≤ 2 / 5)
    (hS' : InStrip (k + 1) Q') (hz' : Zc e' Q') : e' < e := by
  have hk' : 401 ≤ k + 1 := by omega
  obtain ⟨hQ, he01, h5, -⟩ := zero_loc hk he0 he hS hz
  obtain ⟨hQ', he01', -, -⟩ := zero_loc hk' he0' he' hS' hz'
  have hA1 := abs_hfun_zero hk he0 he hS hz
  have hA2 := abs_hfun_zero hk' he0' he' hS' hz'
  have hq := Qk_ge hk
  have hQQ : Qk (k + 1) = Qk k + 2 * π := by unfold Qk; push_cast; ring
  have hQ1 := abs_le.1 hQ
  have hQ2 := abs_le.1 hQ'
  have hgap : 6.2 ≤ Q' - Q := by
    have := Real.pi_gt_d2
    rw [hQQ] at hQ2; linarith
  have hQ0 : 2497 ≤ Q := by linarith
  refine PaperVerify.MLZero.step6 (h := fun e Q => hfun Q e) (Q₁ := Q) (Q₂ := Q')
    (A₁ := 2.2 / Q) (A₂ := 2.2 / Q') (c := 6.8 / Q) ?_ ?_ hA1 hA2 ?_
  · -- monotonicity in `ε`
    intro hle
    have hm := hfun_mono (Q := Q') (a₁ := e) (a₂ := e') (by linarith) he0 he' ⟨hle, le_rfl⟩
      ⟨le_rfl, hle⟩ hle
    have hπ3 := Real.pi_gt_three
    have hπQ : 3 / 2 * Q' ≤ π / 2 * Q' :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have : 0 ≤ (π / 2 * Q' - 3) * (e' - e) :=
      mul_nonneg (by linarith) (by linarith)
    show hfun Q' e ≤ hfun Q' e'
    linarith
  · -- growth in `Q`
    show hfun Q e + 6.8 / Q * (Q' - Q) ≤ hfun Q' e
    have hQ0' : 0 < Q' := by linarith
    have hc := cos_gam_pos he0 (by linarith)
    rw [hfun_eq (by linarith) he0 (by linarith), hfun_eq hQ0' he0 (by linarith),
      Real.log_div (by linarith) hc.ne', Real.log_div hQ0'.ne' hc.ne']
    have hlog : Real.log Q' - Real.log Q ≤ (Q' - Q) / Q := by
      have := Real.log_le_sub_one_of_pos (div_pos hQ0' (by linarith : (0:ℝ) < Q))
      rw [Real.log_div hQ0'.ne' (by linarith)] at this
      have e1 : Q' / Q - 1 = (Q' - Q) / Q := by field_simp
      linarith
    have ht := tan_gam_ge he0.le he01.le
    have htQ : 7.85 / Q ≤ Real.tan (gam e) := by
      refine le_trans ?_ ht
      rw [div_le_iff₀ (by linarith)]
      have hp := Real.pi_gt_d2
      calc (7.85 : ℝ) = 3.14 / 2 * 5 := by norm_num
        _ ≤ π / 2 * (e * Q) := mul_le_mul (by linarith) h5 (by norm_num) (by linarith)
        _ = π * e / 2 * Q := by ring
    have hlog0 : 0 ≤ (Q' - Q) / Q := div_nonneg (by linarith) (by linarith)
    have h1e : (1 - e) * (Real.log Q' - Real.log Q) ≤ (Q' - Q) / Q := by
      have : Real.log Q ≤ Real.log Q' := Real.log_le_log (by linarith) (by linarith)
      exact (mul_le_of_le_one_left (by linarith) (by linarith)).trans hlog
    have hd : (Q' - Q) * Real.tan (gam e) ≥ (Q' - Q) * (7.85 / Q) :=
      mul_le_mul_of_nonneg_left htQ (by linarith)
    have e2 : (Q' - Q) * (7.85 / Q) - (Q' - Q) / Q = 6.85 / Q * (Q' - Q) := by ring
    have e3 : 6.8 / Q * (Q' - Q) ≤ 6.85 / Q * (Q' - Q) := by
      gcongr
      · linarith
    linarith
  · -- the gap beats the two error terms
    have a : 2.2 / Q' ≤ 2.2 / Q := by gcongr; linarith
    have b : 6.8 / Q * 6.2 ≤ 6.8 / Q * (Q' - Q) := by gcongr
    have c : 2.2 / Q + 2.2 / Q < 6.8 / Q * 6.2 := by
      rw [← add_div, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by linarith)]
      norm_num
    linarith

end PaperVerify.MLTail
