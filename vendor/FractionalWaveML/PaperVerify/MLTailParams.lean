import PaperVerify.MLTailH

/-! # The rectangle `Π_k` and its numerical constants

For `q = Q_k ≥ 2517`: `a₁ = 5/(q+0.02)`, `a₂ = (4/π) log(q+0.02)/(q-0.02)`, `b₁ = q - 0.02`,
`b₂ = q + 0.02`, `xl = 0.96 b₁`. -/

open Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

noncomputable def A1 (q : ℝ) : ℝ := 5 / (q + 0.02)
noncomputable def A2 (q : ℝ) : ℝ := 4 / π * Real.log (q + 0.02) / (q - 0.02)
noncomputable def XL (q : ℝ) : ℝ := 0.96 * (q - 0.02)

variable {q : ℝ}

lemma exp_four_le : Real.exp 4 ≤ 55 := by
  have h : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [h]
  have := exp_one_lt
  have h0 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 4 ≤ 2.7183 ^ 4 := by gcongr
    _ ≤ 55 := by norm_num

lemma log_q_ge (hq : 2517 ≤ q) : 4 ≤ Real.log (q + 0.02) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := exp_four_le; linarith

lemma A1_pos (hq : 2517 ≤ q) : 0 < A1 q := by unfold A1; positivity

lemma A1_le_A2 (hq : 2517 ≤ q) : A1 q ≤ A2 q := by
  unfold A1 A2
  have hL := log_q_ge hq
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rw [show 4 / π * Real.log (q + 0.02) * (q + 0.02) = 4 * Real.log (q + 0.02) * (q + 0.02) / π
    by ring, le_div_iff₀ hπ]
  nlinarith

lemma A2_le (hq : 2517 ≤ q) : A2 q ≤ 0.01 := by
  unfold A2
  have hl := log_le_sqrt (Q := q + 0.02) (by linarith)
  set s := Real.sqrt (q + 0.02) with hs
  have hs2 : s ^ 2 = q + 0.02 := Real.sq_sqrt (by linarith)
  have hs50 : 50 ≤ s := by
    rw [hs, show (50:ℝ) = Real.sqrt (50 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hπ3 := Real.pi_gt_three
  have hL0 : 0 ≤ Real.log (q + 0.02) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ (by linarith)]
  have h43 : 4 / π ≤ 4 / 3 := by gcongr
  calc 4 / π * Real.log (q + 0.02) ≤ 4 / 3 * (0.158 * s) := by gcongr
    _ ≤ 0.01 * (q - 0.02) := by nlinarith

lemma A2_pos (hq : 2517 ≤ q) : 0 < A2 q := lt_of_lt_of_le (A1_pos hq) (A1_le_A2 hq)

/-- `ε log Q ≤ 0.04` on `Π_k`. -/
lemma elog_le (hq : 2517 ≤ q) {e Q : ℝ} (he : e ∈ Icc (A1 q) (A2 q))
    (hQ : Q ∈ Icc (q - 0.02) (q + 0.02)) : e * Real.log Q ≤ 0.04 := by
  have he0 : 0 < e := lt_of_lt_of_le (A1_pos hq) he.1
  have hlQ : Real.log Q ≤ Real.log (q + 0.02) := Real.log_le_log (by linarith [hQ.1]) hQ.2
  have hlQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith [hQ.1])
  have hsq := log_sq_le (Q := q + 0.02) (by linarith)
  have hπ3 := Real.pi_gt_three
  have hL0 : 0 ≤ Real.log (q + 0.02) := Real.log_nonneg (by linarith)
  calc e * Real.log Q ≤ A2 q * Real.log (q + 0.02) := mul_le_mul he.2 hlQ hlQ0 (A2_pos hq).le
    _ = 4 / π * (Real.log (q + 0.02) ^ 2 / (q - 0.02)) := by unfold A2; ring
    _ ≤ 4 / 3 * (0.025 * (q + 0.02) / (q - 0.02)) := by
        have : 0 ≤ Real.log (q + 0.02) ^ 2 / (q - 0.02) := div_nonneg (sq_nonneg _) (by linarith)
        gcongr
        linarith
    _ ≤ 0.04 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

lemma XL_ge (hq : 2517 ≤ q) : 2400 ≤ XL q := by unfold XL; linarith

lemma rect_Pi (hq : 2517 ≤ q) : Rect (A1 q) (A2 q) (q - 0.02) (q + 0.02) (XL q) where
  ha1 := A1_pos hq
  ha12 := A1_le_A2 hq
  ha2 := A2_le hq
  hb1 := by linarith
  hb12 := by linarith
  hxl := by have := XL_ge hq; linarith
  hX := fun e he Q hQ => by
    have he0 : 0 < e := lt_of_lt_of_le (A1_pos hq) he.1
    have h := X_ge he0 (he.2.trans (A2_le hq)) (by linarith [hQ.1]) (elog_le hq he hQ)
    unfold XL; linarith [hQ.1]

lemma rad_XL (hq : 2517 ≤ q) : rad (XL q) ≤ 0.001 := by
  have h := XL_ge hq
  unfold rad
  have h1 : 2 / XL q ≤ 0.00084 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 6.48 / XL q ^ 2 ≤ 0.00001 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- the Lipschitz constant in `ε`: `≤ 105 + 0.031 b₁`. -/
lemma Ke_le (hq : 2517 ≤ q) :
    (500 / (A1 q * XL q) + 40 / (A1 q * XL q ^ 2) *
      (1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02))))) / (1 - rad (XL q)) ≤
      105 + 0.031 * (q - 0.02) := by
  have hr := rad_XL hq
  have hr0 : 0 ≤ rad (XL q) := by unfold rad; have := XL_ge hq; positivity
  have hax : 4.79 ≤ A1 q * XL q := by
    unfold A1 XL; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
  have hxl := XL_ge hq
  have hl := log_le_sqrt (Q := 1.0003 * (q + 0.02)) (by nlinarith)
  have hsq : Real.sqrt (1.0003 * (q + 0.02)) ≤ (q - 0.02) / 45 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hL : Real.log (1.0003 * (q + 0.02)) ≤ 0.158 * ((q - 0.02) / 45) := by
    linarith [mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 0.158)]
  have hL0 : 0 ≤ Real.log (1.0003 * (q + 0.02)) := Real.log_nonneg (by nlinarith)
  -- `DX/xl ≤ 1.0425 (0.03 + log)`
  have hDX : 1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02))) / XL q ≤
      1.0425 * (0.03 + Real.log (1.0003 * (q + 0.02))) := by
    rw [div_le_iff₀ (by linarith)]
    unfold XL
    have : 0 ≤ 0.03 + Real.log (1.0003 * (q + 0.02)) := by linarith
    nlinarith
  have e1 : 40 / (A1 q * XL q ^ 2) *
      (1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02)))) =
      40 / (A1 q * XL q) *
      (1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02))) / XL q) := by
    field_simp
  have t1 : 500 / (A1 q * XL q) ≤ 500 / 4.79 := by gcongr
  have t2 : 40 / (A1 q * XL q) ≤ 40 / 4.79 := by gcongr
  have hD0 : 0 ≤ 1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02))) / XL q := by
    have : 0 < XL q := by linarith
    positivity
  have hK : 500 / (A1 q * XL q) + 40 / (A1 q * XL q ^ 2) *
      (1.0003 * (q + 0.02) * (0.03 + Real.log (1.0003 * (q + 0.02)))) ≤
      104.7 + 0.0306 * (q - 0.02) := by
    rw [e1]
    have t3 := mul_le_mul t2 hDX hD0 (by norm_num)
    have : 40 / 4.79 * (1.0425 * (0.03 + Real.log (1.0003 * (q + 0.02)))) ≤
        0.27 + 0.0306 * (q - 0.02) := by nlinarith
    have : (500 : ℝ) / 4.79 ≤ 104.4 := by norm_num
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- the Lipschitz constant in `Q`: `≤ 0.0035`. -/
lemma KQ_le (hq : 2517 ≤ q) :
    40 / (A1 q * XL q ^ 2) * 1.0003 / (1 - rad (XL q)) ≤ 0.0035 := by
  have hr := rad_XL hq
  have hax : 4.79 ≤ A1 q * XL q := by
    unfold A1 XL; rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
  have hxl := XL_ge hq
  have e1 : 40 / (A1 q * XL q ^ 2) = 40 / (A1 q * XL q) / XL q := by
    field_simp
  rw [e1, div_le_iff₀ (by linarith)]
  have t1 : 40 / (A1 q * XL q) ≤ 40 / 4.79 := by gcongr
  have t2 : 40 / (A1 q * XL q) / XL q ≤ 40 / 4.79 / 2400 := by
    calc 40 / (A1 q * XL q) / XL q ≤ 40 / 4.79 / XL q := by gcongr
      _ ≤ 40 / 4.79 / 2400 := by gcongr
  nlinarith

end PaperVerify.MLTail
