import PaperVerify.MLTailParams
import PaperVerify.MLZerosTail

/-! # prop:tail, Steps 1–2: the zeros in `S_k` lie in `Π_k`

In the coordinates `(ε, Q)`: a zero of `E_{1-ε}(-i X(ε,Q))` with `0 < ε ≤ 2/5` and
`2πk - 3π/2 < Q ≤ 2πk + π/2` (`k ≥ 401`) satisfies the phase/modulus equations with `m = -k`,
`|Q - Q_k| ≤ 0.0194`, `ε < 0.01`, `εQ ≥ 5` and `ε ≤ (4/π) log Q / Q`. -/

open Complex Real Set

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- the zero set in coordinates. -/
def Zc (e Q : ℝ) : Prop := PaperVerify.Fractional.mittagLeffler (1 - e) 1 (zc (X e Q)) = 0

/-- the strip `S_k` in the `Q` coordinate. -/
def InStrip (k : ℕ) (Q : ℝ) : Prop := 2 * π * k - 3 * π / 2 < Q ∧ Q ≤ 2 * π * k + π / 2

/-- `Q_k = 2πk - π/2`. -/
noncomputable def Qk (k : ℕ) : ℝ := 2 * π * k - π / 2

lemma Qk_ge {k : ℕ} (hk : 401 ≤ k) : 2517 ≤ Qk k := by
  unfold Qk
  have hk' : (401 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.pi_gt_d4
  nlinarith

lemma strip_Q_ge {k : ℕ} (hk : 401 ≤ k) {Q : ℝ} (hS : InStrip k Q) : 2514 < Q := by
  have hk' : (401 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.pi_gt_d4
  have := hS.1
  nlinarith

/-- Step 1: `|δ| ≤ 0.019` on `S_k`. -/
lemma step1 {k : ℕ} (hk : 401 ≤ k) {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5) (hS : InStrip k Q) :
    109 ≤ X e Q ∧ ‖dt e Q‖ ≤ 0.019 := by
  have hQ := strip_Q_ge hk hS
  have hc := cos_gam_pos he0 (by linarith)
  have hc1 := Real.cos_le_one (gam e)
  have hρ : Q ≤ Q / Real.cos (gam e) := by rw [le_div_iff₀ hc]; nlinarith
  have hx : 109 ≤ X e Q := step1_x_ge hQ hρ (by linarith) (by linarith)
  refine ⟨hx, ?_⟩
  exact (norm_delta_le (by linarith) (by linarith) (by linarith)).trans (step1_delta hx)

lemma abs_arg_le {d : ℂ} {r : ℝ} (hr : r < 1) (hd : ‖d‖ ≤ r) :
    |arg (1 + d)| ≤ ‖d‖ / (1 - r) ∧ |Real.log ‖1 + d‖| ≤ ‖d‖ / (1 - r) := by
  have h := PM_lip_aux (d₂ := 0) hr hd (by simp; linarith [norm_nonneg d])
  simp only [add_zero, Complex.arg_one, sub_zero, norm_one, Real.log_one] at h
  exact h

/-- the zero equation on `S_k` (with `m = -k`). -/
theorem zero_char {k : ℕ} (hk : 401 ≤ k) {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5)
    (hS : InStrip k Q) :
    Zc e Q ↔ (Q - Qk k + Pf e Q = 0 ∧ hfun Q e + Mf e Q = 0) := by
  have hQ := strip_Q_ge hk hS
  obtain ⟨-, hδ⟩ := step1 hk he0 he hS
  have hδ1 : ‖delta (1 - e) (X e Q)‖ < 1 := by unfold dt at hδ; linarith
  unfold Zc
  rw [ml_zero_iff_log he0 (by linarith) (by linarith) hδ1]
  unfold Pf Mf dt Qk
  constructor
  · rintro ⟨m, h1, h2⟩
    have ha := PaperVerify.MLZero.abs_arg_lt hδ1
    obtain ⟨hm, -⟩ := PaperVerify.MLZero.strip_index (k := (k : ℤ)) (m := m) (by linarith)
      (by push_cast; exact hS.1) (by push_cast; exact hS.2) ha h1
    rw [hm] at h1; push_cast at h1
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨-(k : ℤ), ?_, ?_⟩
    · push_cast; linarith
    · linarith

lemma exp_47 : 101.1 ≤ Real.exp 4.7 := by
  have h1 : Real.exp 4.7 = Real.exp 1 ^ 4 * Real.exp 0.7 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
  have h2 := Real.quadratic_le_exp_of_nonneg (x := 0.7) (by norm_num)
  have h3 : (2.718 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; exact exp_one_gt.le
  rw [h1]
  have : (101.1 : ℝ) ≤ 2.718 ^ 4 * (1 + 0.7 + 0.7 ^ 2 / 2) := by norm_num
  nlinarith [Real.exp_pos 0.7, pow_pos (Real.exp_pos 1) 4]

/-- `h(0.01, Q) ≥ 1` for `Q ≥ 2514`. -/
lemma hfun_001 {Q : ℝ} (hQ : 2514 ≤ Q) : 1 ≤ hfun Q 0.01 := by
  have ht := tan_gam_ge (e := 0.01) (by norm_num) le_rfl
  have hG := Gamma_le_inv (t := 0.01) (by norm_num) (by norm_num)
  have hGp := Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 0.01)
  have hX := X_le (e := 0.01) (by norm_num) le_rfl (by linarith : 1 ≤ Q)
  have hXp := X_pos (e := 0.01) (by norm_num) (by norm_num) (by linarith : 0 < Q)
  have hπ := Real.pi_gt_d4
  have hl := log_le_sqrt (by linarith : 2500 ≤ Q)
  have hY : Real.Gamma 0.01 * X 0.01 Q / (1 - 0.01) ≤ 101.1 * Q := by
    rw [div_le_iff₀ (by norm_num)]
    have := mul_le_mul hG hX hXp.le (by norm_num)
    norm_num at this ⊢; nlinarith
  have hYp : 0 < Real.Gamma 0.01 * X 0.01 Q / (1 - 0.01) := by positivity
  have hlog : Real.log (Real.Gamma 0.01 * X 0.01 Q / (1 - 0.01)) ≤ 4.7 + 0.158 * Real.sqrt Q := by
    calc _ ≤ Real.log (101.1 * Q) := Real.log_le_log hYp hY
      _ = Real.log 101.1 + Real.log Q := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 4.7 + 0.158 * Real.sqrt Q := by
          have : Real.log 101.1 ≤ 4.7 := by
            rw [Real.log_le_iff_le_exp (by norm_num)]; exact exp_47
          linarith
  have hs : 50 ≤ Real.sqrt Q := by
    rw [show (50:ℝ) = Real.sqrt (50 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt (by linarith)
  have e1 : hfun Q 0.01 = Q * Real.tan (gam 0.01) -
      Real.log (Real.Gamma 0.01 * X 0.01 Q / (1 - 0.01)) := rfl
  rw [e1]
  have : Q * (π * 0.01 / 2) ≤ Q * Real.tan (gam 0.01) := by gcongr
  nlinarith

/-- Steps 1–2: localization of the zeros. -/
theorem zero_loc {k : ℕ} (hk : 401 ≤ k) {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5)
    (hS : InStrip k Q) (hz : Zc e Q) :
    |Q - Qk k| ≤ 0.0194 ∧ e < 0.01 ∧ 5 ≤ e * Q ∧ e ≤ 4 / π * Real.log Q / Q := by
  have hQ := strip_Q_ge hk hS
  obtain ⟨hx109, hδ⟩ := step1 hk he0 he hS
  obtain ⟨h1, h2⟩ := (zero_char hk he0 he hS).1 hz
  obtain ⟨hP, hM⟩ := abs_arg_le (r := 0.019) (by norm_num) hδ
  have hP' : |Pf e Q| ≤ 0.0194 := by
    unfold Pf; refine hP.trans ?_; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hM' : |Mf e Q| ≤ 0.0194 := by
    unfold Mf; refine hM.trans ?_; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hh : |hfun Q e| ≤ 0.0194 := by
    rw [show hfun Q e = -Mf e Q by linarith, abs_neg]; exact hM'
  refine ⟨?_, ?_⟩
  · rw [show Q - Qk k = -Pf e Q by linarith, abs_neg]; exact hP'
  -- `ε < 0.01`
  have he01 : e < 0.01 := by
    by_contra hcon
    push Not at hcon
    have hm := hfun_mono (Q := Q) (a₁ := 0.01) (a₂ := 2 / 5) (by linarith) (by norm_num)
      le_rfl ⟨hcon, he⟩ ⟨le_rfl, by norm_num⟩ hcon
    have h001 := hfun_001 (by linarith : 2514 ≤ Q)
    have hκ : 0 ≤ (π / 2 * Q - 3) * (e - 0.01) := by
      have := Real.pi_gt_three
      apply mul_nonneg <;> nlinarith
    have := (abs_le.1 hh).2
    linarith
  refine ⟨he01, ?_⟩
  have hQ0 : 0 < Q := by linarith
  have hXp := X_pos he0 (by linarith) hQ0
  have hG := Real.Gamma_pos_of_pos he0
  have hdef : hfun Q e = Q * Real.tan (gam e) - Real.log (Real.Gamma e * X e Q / (1 - e)) := rfl
  have hhb := abs_le.1 hh
  -- `εQ ≥ 5`
  have h5 : 5 ≤ e * Q := by
    have ht := tan_gam_le he0.le he01.le
    have hGe := Gamma_ge_inv he0 he01.le
    have hXs := X_ge_sqrt he0 he01.le (by linarith : 1 ≤ Q)
    have hs : 50 ≤ Real.sqrt Q := by
      rw [show (50:ℝ) = Real.sqrt (50 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hY : 4900 ≤ Real.Gamma e * X e Q / (1 - e) := by
      rw [le_div_iff₀ (by linarith)]
      have h100 : 100 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
      have : 0.98 / e = 0.98 * (1 / e) := by ring
      have hGe' : 98 ≤ Real.Gamma e := by rw [this] at hGe; linarith
      have := mul_le_mul hGe' (hs.trans hXs) (by norm_num) hG.le
      nlinarith
    have hlog : 8.02 ≤ Real.log (Real.Gamma e * X e Q / (1 - e)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_802.trans hY
    have : Q * Real.tan (gam e) ≤ Q * (1.6 * e) := by gcongr
    nlinarith
  refine ⟨h5, ?_⟩
  -- `ε ≤ (4/π) log Q / Q`
  have hπ := Real.pi_pos
  have ht := tan_gam_ge he0.le he01.le
  have hGi := Gamma_le_inv he0 (by linarith)
  have hX := X_le he0 he01.le (by linarith : 1 ≤ Q)
  have hY : Real.Gamma e * X e Q / (1 - e) ≤ 0.2021 * Q ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h1e : 1 / e ≤ Q / 5 := by
      rw [div_le_div_iff₀ he0 (by norm_num)]; linarith
    have := mul_le_mul (hGi.trans h1e) hX hXp.le (by positivity)
    nlinarith
  have hYp : 0 < Real.Gamma e * X e Q / (1 - e) := by
    have : 0 < 1 - e := by linarith
    positivity
  have hlog : Real.log (Real.Gamma e * X e Q / (1 - e)) ≤ Real.log 0.2021 + 2 * Real.log Q := by
    calc _ ≤ Real.log (0.2021 * Q ^ 2) := Real.log_le_log hYp hY
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hl2 : Real.log 0.2021 ≤ -0.7 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 0.2021); linarith
  have : Q * (π * e / 2) ≤ Q * Real.tan (gam e) := by gcongr
  rw [le_div_iff₀ hQ0, div_mul_eq_mul_div, le_div_iff₀ hπ]
  nlinarith

/-- every zero in `S_k` lies in `Π_k`. -/
theorem zero_mem_Pi {k : ℕ} (hk : 401 ≤ k) {e Q : ℝ} (he0 : 0 < e) (he : e ≤ 2 / 5)
    (hS : InStrip k Q) (hz : Zc e Q) :
    e ∈ Icc (A1 (Qk k)) (A2 (Qk k)) ∧ Q ∈ Icc (Qk k - 0.02) (Qk k + 0.02) := by
  obtain ⟨hQ, -, h5, hup⟩ := zero_loc hk he0 he hS hz
  have hq := Qk_ge hk
  have hQ' := abs_le.1 hQ
  have hQ0 : 0 < Q := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
  · unfold A1
    rw [div_le_iff₀ (by linarith)]; nlinarith
  · refine hup.trans ?_
    unfold A2
    have hl : Real.log Q ≤ Real.log (Qk k + 0.02) := Real.log_le_log hQ0 (by linarith)
    have hl0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
    have hπ := Real.pi_pos
    rw [div_le_div_iff₀ hQ0 (by linarith)]
    have : 0 ≤ 4 / π := by positivity
    have a := mul_le_mul_of_nonneg_left hl this
    have b : Qk k - 0.02 ≤ Q := by linarith
    have c : 0 ≤ 4 / π * Real.log Q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left b c, mul_le_mul_of_nonneg_left a hQ0.le]

end PaperVerify.MLTail
