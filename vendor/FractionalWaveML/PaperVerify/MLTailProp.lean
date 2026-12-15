import PaperVerify.MLTailLoc
import PaperVerify.MLZeroTail

/-! # **prop:tail** (Steps 3–5), unconditionally

For `k ≥ 401` the function `E_α(-ix)` has exactly one zero in the strip `S_k` (coordinates
`(ε,Q)`, `0 < ε ≤ 2/5`), and it satisfies `5/Q ≤ ε ≤ (4/π) log Q/Q`, `|Q - Q_k| ≤ 0.02`. -/

open Complex Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

variable {q : ℝ}

section rect

variable (hq : 2517 ≤ q)
include hq

lemma rad_lt : rad (XL q) < 1 := by have := rad_XL hq; linarith

lemma PM_e {Q e₁ e₂ : ℝ} (hQ : Q ∈ Icc (q - 0.02) (q + 0.02)) (h1 : e₁ ∈ Icc (A1 q) (A2 q))
    (h2 : e₂ ∈ Icc (A1 q) (A2 q)) :
    |Pf e₁ Q - Pf e₂ Q| ≤ (105 + 0.031 * (q - 0.02)) * |e₁ - e₂| ∧
      |Mf e₁ Q - Mf e₂ Q| ≤ (105 + 0.031 * (q - 0.02)) * |e₁ - e₂| := by
  have R := rect_Pi hq
  have hr := rad_XL hq
  have hn1 := norm_dt_le R h1 hQ
  have hn2 := norm_dt_le R h2 hQ
  have hL := dt_lip_e R hQ h1 h2
  have hK := Ke_le hq
  have hab := PM_lip_aux (rad_lt hq) hn1 hn2
  have key : ‖dt e₁ Q - dt e₂ Q‖ / (1 - rad (XL q)) ≤ (105 + 0.031 * (q - 0.02)) * |e₁ - e₂| := by
    rw [div_le_iff₀ (by linarith)]
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).1 hK) (abs_nonneg (e₁ - e₂))
    nlinarith [abs_nonneg (e₁ - e₂)]
  exact ⟨hab.1.trans key, hab.2.trans key⟩

lemma PM_Q {e Q₁ Q₂ : ℝ} (he : e ∈ Icc (A1 q) (A2 q)) (h1 : Q₁ ∈ Icc (q - 0.02) (q + 0.02))
    (h2 : Q₂ ∈ Icc (q - 0.02) (q + 0.02)) :
    |Pf e Q₁ - Pf e Q₂| ≤ 0.0035 * |Q₁ - Q₂| ∧ |Mf e Q₁ - Mf e Q₂| ≤ 0.0035 * |Q₁ - Q₂| := by
  have R := rect_Pi hq
  have hr := rad_XL hq
  have hn1 := norm_dt_le R he h1
  have hn2 := norm_dt_le R he h2
  have hL := dt_lip_Q R he h1 h2
  have hK := KQ_le hq
  have hab := PM_lip_aux (rad_lt hq) hn1 hn2
  have key : ‖dt e Q₁ - dt e Q₂‖ / (1 - rad (XL q)) ≤ 0.0035 * |Q₁ - Q₂| := by
    rw [div_le_iff₀ (by linarith)]
    have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).1 hK) (abs_nonneg (Q₁ - Q₂))
    nlinarith [abs_nonneg (Q₁ - Q₂)]
  exact ⟨hab.1.trans key, hab.2.trans key⟩

lemma PM_small {e Q : ℝ} (he : e ∈ Icc (A1 q) (A2 q)) (hQ : Q ∈ Icc (q - 0.02) (q + 0.02)) :
    |Pf e Q| ≤ 0.0011 ∧ |Mf e Q| ≤ 0.0011 := by
  have R := rect_Pi hq
  have hr := rad_XL hq
  have hn := norm_dt_le R he hQ
  obtain ⟨h1, h2⟩ := abs_arg_le (r := 0.001) (by norm_num) (hn.trans hr)
  have : ‖dt e Q‖ / (1 - 0.001) ≤ 0.0011 := by rw [div_le_iff₀ (by norm_num)]; linarith
  exact ⟨h1.trans this, h2.trans this⟩

lemma hfun_A1_le {Q : ℝ} (hQ : Q ∈ Icc (q - 0.02) (q + 0.02)) : hfun Q (A1 q) ≤ -0.02 := by
  have R := rect_Pi hq
  set e := A1 q with he
  have he0 : 0 < e := A1_pos hq
  have he1 : e ≤ 0.01 := (A1_le_A2 hq).trans (A2_le hq)
  have hmem : e ∈ Icc (A1 q) (A2 q) := ⟨le_rfl, A1_le_A2 hq⟩
  have hX := R.hX e hmem Q hQ
  have hxl := XL_ge hq
  have hG := Real.Gamma_pos_of_pos he0
  have hGe := Gamma_ge_inv he0 he1
  have ht := tan_gam_le he0.le he1
  have hdef : hfun Q e = Q * Real.tan (gam e) - Real.log (Real.Gamma e * X e Q / (1 - e)) := rfl
  have hQ0 : 0 < Q := by linarith [hQ.1]
  have hQt : Q * Real.tan (gam e) ≤ 8 := by
    calc Q * Real.tan (gam e) ≤ Q * (1.6 * e) := by gcongr
      _ = 8 * (Q / (q + 0.02)) := by rw [he]; unfold A1; ring
      _ ≤ 8 * 1 := by gcongr; rw [div_le_one (by linarith)]; exact hQ.2
      _ = 8 := by ring
  have hY : 4900 ≤ Real.Gamma e * X e Q / (1 - e) := by
    rw [le_div_iff₀ (by linarith)]
    have hinv : 0.98 / e = 0.98 * (q + 0.02) / 5 := by rw [he]; unfold A1; field_simp
    rw [hinv] at hGe
    have := mul_le_mul hGe hX (by linarith) hG.le
    unfold XL at this
    nlinarith
  have hlog : 8.02 ≤ Real.log (Real.Gamma e * X e Q / (1 - e)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_802.trans hY
  rw [hdef]; linarith

lemma hfun_A2_ge {Q : ℝ} (hQ : Q ∈ Icc (q - 0.02) (q + 0.02)) : 1 ≤ hfun Q (A2 q) := by
  set e := A2 q with he
  have he0 : 0 < e := A2_pos hq
  have he1 : e ≤ 0.01 := A2_le hq
  have hQ0 : 0 < Q := by linarith [hQ.1]
  set L := Real.log (q + 0.02) with hLdef
  have hL4 : 4 ≤ L := log_q_ge hq
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d4
  have ht := tan_gam_ge he0.le he1
  have hGi := Gamma_le_inv he0 (by linarith)
  have hG := Real.Gamma_pos_of_pos he0
  have hX := X_le he0 he1 (by linarith [hQ.1] : 1 ≤ Q)
  have hXp := X_pos he0 (by linarith) hQ0
  have hdef : hfun Q e = Q * Real.tan (gam e) - Real.log (Real.Gamma e * X e Q / (1 - e)) := rfl
  have he_eq : e = 4 / π * L / (q - 0.02) := rfl
  -- `Q tan γ ≥ 2L`
  have hQt : 2 * L ≤ Q * Real.tan (gam e) := by
    calc 2 * L ≤ Q * (π * e / 2) := by
          rw [he_eq]
          rw [show Q * (π * (4 / π * L / (q - 0.02)) / 2) = 2 * L * (Q / (q - 0.02)) by
            field_simp; ring]
          have : 1 ≤ Q / (q - 0.02) := by rw [le_div_iff₀ (by linarith)]; linarith [hQ.1]
          nlinarith
      _ ≤ Q * Real.tan (gam e) := by gcongr
  -- `Γ x / α ≤ 0.7937 (q+0.02)² / L`
  have hY : Real.Gamma e * X e Q / (1 - e) ≤ 0.7937 * (q + 0.02) ^ 2 / L := by
    have h1e : 1 / e = π * (q - 0.02) / (4 * L) := by rw [he_eq]; field_simp
    have hGb : Real.Gamma e ≤ π * (q - 0.02) / (4 * L) := h1e ▸ hGi
    have hXb : X e Q ≤ 1.0003 * (q + 0.02) := hX.trans (by linarith [hQ.2])
    rw [div_le_iff₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul hGb hXb hXp.le (div_nonneg (mul_nonneg hπ.le (by linarith)) (by linarith))
    have e2 : π * (q - 0.02) / (4 * L) * (1.0003 * (q + 0.02)) * L =
        π * (q - 0.02) * (1.0003 * (q + 0.02)) / 4 := by field_simp
    have hmul := mul_le_mul_of_nonneg_right this (by linarith : (0:ℝ) ≤ L)
    rw [e2] at hmul
    nlinarith
  have hYp : 0 < Real.Gamma e * X e Q / (1 - e) := by
    have : 0 < 1 - e := by linarith
    positivity
  have hlog : Real.log (Real.Gamma e * X e Q / (1 - e)) ≤ 2 * L - Real.log L := by
    calc _ ≤ Real.log (0.7937 * (q + 0.02) ^ 2 / L) := Real.log_le_log hYp hY
      _ = Real.log 0.7937 + 2 * L - Real.log L := by
          rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow]; push_cast; ring
      _ ≤ 2 * L - Real.log L := by
          have : Real.log 0.7937 ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
          linarith
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := exp_one_lt; linarith
  rw [hdef]; linarith

end rect

/-- the numerical bracket of Step 4 is positive. -/
lemma bracket_pos (hq : 2517 ≤ q) :
    0 < (π / 2 * (q - 0.02) - 3) - (105 + 0.031 * (q - 0.02)) -
      (0.017 + 0.0035) * (105 + 0.031 * (q - 0.02)) / (1 - 0.0035) := by
  have := Real.pi_gt_d4
  have h : (0.017 + 0.0035) * (105 + 0.031 * (q - 0.02)) / (1 - 0.0035) ≤
      0.0206 * (105 + 0.031 * (q - 0.02)) := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

/-- **prop:tail** (existence and uniqueness in `S_k`, localization). -/
theorem prop_tail_coord {k : ℕ} (hk : 401 ≤ k) :
    (∃ e Q, 0 < e ∧ e ≤ 2 / 5 ∧ InStrip k Q ∧ Zc e Q) ∧
    (∀ e Q e' Q', 0 < e → e ≤ 2 / 5 → InStrip k Q → Zc e Q →
      0 < e' → e' ≤ 2 / 5 → InStrip k Q' → Zc e' Q' → e = e' ∧ Q = Q') ∧
    (∀ e Q, 0 < e → e ≤ 2 / 5 → InStrip k Q → Zc e Q →
      5 / Q ≤ e ∧ e ≤ 4 / π * Real.log Q / Q ∧ |Q - Qk k| ≤ 0.02 ∧
        ‖dt e Q‖ ≤ 2 / X e Q + 6.48 / X e Q ^ 2) := by
  set q := Qk k with hqdef
  have hq := Qk_ge hk
  have R := rect_Pi hq
  have hπ3 := Real.pi_gt_three
  -- the hypotheses of `rect_unique` / `rect_exists`
  have hPe : ∀ Q ∈ Icc (q - 0.02) (q + 0.02), ∀ e₁ ∈ Icc (A1 q) (A2 q), ∀ e₂ ∈ Icc (A1 q) (A2 q),
      |Pf e₁ Q - Pf e₂ Q| ≤ (105 + 0.031 * (q - 0.02)) * |e₁ - e₂| :=
    fun Q hQ e₁ h1 e₂ h2 => (PM_e hq hQ h1 h2).1
  have hMe : ∀ Q ∈ Icc (q - 0.02) (q + 0.02), ∀ e₁ ∈ Icc (A1 q) (A2 q), ∀ e₂ ∈ Icc (A1 q) (A2 q),
      |Mf e₁ Q - Mf e₂ Q| ≤ (105 + 0.031 * (q - 0.02)) * |e₁ - e₂| :=
    fun Q hQ e₁ h1 e₂ h2 => (PM_e hq hQ h1 h2).2
  have hPQ : ∀ e ∈ Icc (A1 q) (A2 q), ∀ Q₁ ∈ Icc (q - 0.02) (q + 0.02),
      ∀ Q₂ ∈ Icc (q - 0.02) (q + 0.02), |Pf e Q₁ - Pf e Q₂| ≤ 0.0035 * |Q₁ - Q₂| :=
    fun e he Q₁ h1 Q₂ h2 => (PM_Q hq he h1 h2).1
  have hMQ : ∀ e ∈ Icc (A1 q) (A2 q), ∀ Q₁ ∈ Icc (q - 0.02) (q + 0.02),
      ∀ Q₂ ∈ Icc (q - 0.02) (q + 0.02), |Mf e Q₁ - Mf e Q₂| ≤ 0.0035 * |Q₁ - Q₂| :=
    fun e he Q₁ h1 Q₂ h2 => (PM_Q hq he h1 h2).2
  have hhe : ∀ Q ∈ Icc (q - 0.02) (q + 0.02), ∀ e₁ ∈ Icc (A1 q) (A2 q),
      ∀ e₂ ∈ Icc (A1 q) (A2 q), e₂ ≤ e₁ →
      (π / 2 * (q - 0.02) - 3) * (e₁ - e₂) ≤ (fun e Q => hfun Q e) e₁ Q - (fun e Q => hfun Q e) e₂ Q := by
    intro Q hQ e₁ h1 e₂ h2 hle
    have hm := hfun_mono (Q := Q) (by linarith [hQ.1]) (A1_pos hq) ((A2_le hq).trans (by norm_num))
      h1 h2 hle
    have : (π / 2 * (q - 0.02) - 3) * (e₁ - e₂) ≤ (π / 2 * Q - 3) * (e₁ - e₂) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      nlinarith [hQ.1, Real.pi_pos]
    exact this.trans hm
  have hhQ : ∀ e ∈ Icc (A1 q) (A2 q), ∀ Q₁ ∈ Icc (q - 0.02) (q + 0.02),
      ∀ Q₂ ∈ Icc (q - 0.02) (q + 0.02),
      |(fun e Q => hfun Q e) e Q₁ - (fun e Q => hfun Q e) e Q₂| ≤ 0.017 * |Q₁ - Q₂| := by
    intro e he Q₁ h1 Q₂ h2
    have he0 : 0 < e := lt_of_lt_of_le (A1_pos hq) he.1
    have he1 : e ≤ 0.01 := he.2.trans (A2_le hq)
    refine (hfun_lip_Q he0 he1 (by linarith) h1.1 h2.1).trans ?_
    gcongr
    have : 1 / (q - 0.02) ≤ 0.001 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hmemP : ∀ e Q, 0 < e → e ≤ 2 / 5 → InStrip k Q → Zc e Q →
      e ∈ Icc (A1 q) (A2 q) ∧ Q ∈ Icc (q - 0.02) (q + 0.02) :=
    fun e Q he0 he hS hz => zero_mem_Pi hk he0 he hS hz
  have hzc : ∀ e Q, 0 < e → e ≤ 2 / 5 → InStrip k Q → Zc e Q →
      Q - q + Pf e Q = 0 ∧ (fun e Q => hfun Q e) e Q + Mf e Q = 0 :=
    fun e Q he0 he hS hz => (zero_char hk he0 he hS).1 hz
  -- strip membership of `Π_k`
  have hPiS : ∀ Q ∈ Icc (q - 0.02) (q + 0.02), InStrip k Q := by
    intro Q hQ
    unfold InStrip
    have : q = 2 * π * k - π / 2 := rfl
    constructor <;> nlinarith [hQ.1, hQ.2]
  refine ⟨?_, ?_, ?_⟩
  · -- existence
    have hsmall := fun e he Q hQ => PM_small hq (e := e) (Q := Q) he hQ
    obtain ⟨e, he, Q, hQ, h1, h2⟩ := PaperVerify.MLZero.rect_exists (Qk := q)
      (P := Pf) (M := Mf) (h := fun e Q => hfun Q e) (A1_le_A2 hq) (by linarith) hPe hPQ
      (by linarith) (by norm_num)
      (continuousOn_of_lip (by linarith) (by norm_num) hPe hPQ)
      ((continuousOn_hfun (A1_pos hq) (by linarith [A2_le hq]) (by linarith)).add
        (continuousOn_of_lip (F := Mf) (by linarith) (by norm_num) hMe hMQ))
      (fun e he => by
        have := (abs_le.1 (hsmall e he (q - 0.02) ⟨le_rfl, by linarith⟩).1).2; linarith)
      (fun e he => by
        have := (abs_le.1 (hsmall e he (q + 0.02) ⟨by linarith, le_rfl⟩).1).1; linarith)
      (fun Q hQ => by
        have := (abs_le.1 (hsmall (A1 q) ⟨le_rfl, A1_le_A2 hq⟩ Q hQ).2).2
        have := hfun_A1_le hq hQ
        linarith)
      (fun Q hQ => by
        have := (abs_le.1 (hsmall (A2 q) ⟨A1_le_A2 hq, le_rfl⟩ Q hQ).2).1
        have := hfun_A2_ge hq hQ
        linarith)
    have he0 : 0 < e := lt_of_lt_of_le (A1_pos hq) he.1
    have he1 : e ≤ 2 / 5 := he.2.trans ((A2_le hq).trans (by norm_num))
    exact ⟨e, Q, he0, he1, hPiS Q hQ, (zero_char hk he0 he1 (hPiS Q hQ)).2 ⟨h1, h2⟩⟩
  · -- uniqueness
    intro e Q e' Q' he0 he hS hz he0' he' hS' hz'
    obtain ⟨m1, m2⟩ := hmemP e Q he0 he hS hz
    obtain ⟨m1', m2'⟩ := hmemP e' Q' he0' he' hS' hz'
    exact PaperVerify.MLZero.rect_unique (Qk := q) (P := Pf) (M := Mf)
      (h := fun e Q => hfun Q e) hPe hPQ hMe hMQ hhe hhQ (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (bracket_pos hq) m1 m2 m1' m2' (hzc e Q he0 he hS hz) (hzc e' Q' he0' he' hS' hz')
  · -- bounds
    intro e Q he0 he hS hz
    obtain ⟨hQ, -, h5, hup⟩ := zero_loc hk he0 he hS hz
    have hQ0 : 0 < Q := by linarith [strip_Q_ge hk hS]
    refine ⟨by rw [div_le_iff₀ hQ0]; linarith, hup, by linarith, ?_⟩
    exact norm_delta_le (by linarith) (by linarith) (X_pos he0 (by linarith) hQ0)

end PaperVerify.MLTail
