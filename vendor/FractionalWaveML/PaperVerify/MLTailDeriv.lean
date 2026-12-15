import PaperVerify.MLTailDelta
import PaperVerify.MLTailGamma
import PaperVerify.MLZerosR1

/-! # prop:tail, Step 3: derivative bounds for `δ = -R Γ(1-α) z`

For `0.99 ≤ α < 1`, `x ≥ 100`, `ε = 1 - α` (crude constants; the paper's sharper constants are
not needed, only `Λ_ε ≪ κ_ε ≈ 3950`):
* `‖R‖ ≤ 6ε/x²`,
* `‖∂_x δ‖ ≤ 40/(εx²)`,
* `‖∂_α δ‖ ≤ 500/(εx)`. -/

open Complex Real MeasureTheory Set Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma trig_bounds {α : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) :
    1 / 2 ≤ -Real.cos (π * α) ∧ -Real.cos (π * α) ≤ 1 ∧ 0 ≤ Real.sin (π * α) ∧
      Real.sin (π * α) ≤ π * (1 - α) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_le_four
  have e1 : -Real.cos (π * α) = Real.cos (π * (1 - α)) := by
    rw [show π * (1 - α) = π - π * α by ring, Real.cos_pi_sub]
  have e2 : Real.sin (π * α) = Real.sin (π * (1 - α)) := by
    rw [show π * (1 - α) = π - π * α by ring, Real.sin_pi_sub]
  have he : 0 ≤ π * (1 - α) := by nlinarith
  have he' : π * (1 - α) ≤ 0.04 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; have := Real.one_sub_sq_div_two_le_cos (x := π * (1 - α)); nlinarith
  · rw [e1]; exact Real.cos_le_one _
  · rw [e2]; exact Real.sin_nonneg_of_nonneg_of_le_pi he (by nlinarith)
  · rw [e2]; exact (le_abs_self _).trans (Real.abs_sin_le_abs.trans (abs_of_nonneg he).le)

/-- `‖R‖ ≤ 6ε/x²`. -/
theorem norm_RM1_le {α x : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) (hx : 1 ≤ x) :
    ‖RM α x 1‖ ≤ 6 * (1 - α) / x ^ 2 := by
  obtain ⟨hc, -, hs0, hs⟩ := trig_bounds hα hα1
  have hx0 : 0 < x := by linarith
  have hR := norm_R1_le (by linarith : (1:ℝ)/2 < α) hα1.le hx0
  set c := -Real.cos (π * α)
  have hG2 : Real.Gamma (2 * α) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  have hG3 : Real.Gamma (3 * α) ≤ 2 := Gamma_le_two_of_mem ⟨by linarith, by linarith⟩
  have hG2p := Real.Gamma_pos_of_pos (by linarith : 0 < 2 * α)
  have hG3p := Real.Gamma_pos_of_pos (by linarith : 0 < 3 * α)
  have hπ := Real.pi_pos
  refine hR.trans ?_
  have hc0 : 0 ≤ c := by linarith
  have h1 : Real.sin (π * α) / (π * c) ≤ (1 - α) / c := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs hc0]
  have h2 : Real.Gamma (3 * α) / x ^ 3 + 2 * c * Real.Gamma (2 * α) / x ^ 2 ≤
      2 / x ^ 3 + 2 * c / x ^ 2 := by
    have a : Real.Gamma (3 * α) / x ^ 3 ≤ 2 / x ^ 3 := by gcongr
    have b : 2 * c * Real.Gamma (2 * α) / x ^ 2 ≤ 2 * c / x ^ 2 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [mul_nonneg hc0 (sub_nonneg.2 hG2)]
    linarith
  have h3 : 2 / (c * x ^ 3) ≤ 4 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx23 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (pow_pos hx0 3).le]
  have he : 0 ≤ 1 - α := by linarith
  calc Real.sin (π * α) / (π * c) * (Real.Gamma (3 * α) / x ^ 3 + 2 * c * Real.Gamma (2 * α) / x ^ 2)
      ≤ (1 - α) / c * (2 / x ^ 3 + 2 * c / x ^ 2) := by gcongr
    _ = (1 - α) * (2 / (c * x ^ 3) + 2 / x ^ 2) := by field_simp
    _ ≤ (1 - α) * (4 / x ^ 2 + 2 / x ^ 2) := by gcongr
    _ = 6 * (1 - α) / x ^ 2 := by ring

/-- the `x`-derivative of `R` (`M = 1`). -/
noncomputable def dRx (α x : ℝ) : ℂ := -(1 / π : ℂ) * ∫ r in Ioi (0:ℝ), dRMint α x 1 r

/-- the `α`-derivative of `R` (`M = 1`). -/
noncomputable def dRa (α x : ℝ) : ℂ := -(1 / π : ℂ) * ∫ r in Ioi (0:ℝ), dαRMint α x 1 r

lemma div_bound {N c x : ℝ} {n : ℕ} (hx : 0 < x) (hc : 1 / 2 ≤ c) (hN : 0 ≤ N) :
    N / (c * x ^ n) ≤ 2 * N / x ^ n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ N * x ^ n := by positivity
  nlinarith

lemma div_bound2 {N c x : ℝ} {n : ℕ} (hx : 0 < x) (hc : 1 / 2 ≤ c) (hN : 0 ≤ N) :
    N / (c ^ 2 * x ^ n) ≤ 4 * N / x ^ n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ N * x ^ n := by positivity
  have : 1 / 4 ≤ c ^ 2 := by nlinarith
  nlinarith

/-- `‖∂_x R‖ ≤ 32/x³`. -/
theorem norm_dRx_le {α x : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) (hx : 1 ≤ x) :
    ‖dRx α x‖ ≤ 32 / x ^ 3 := by
  obtain ⟨hc, hc1, -, -⟩ := trig_bounds hα hα1
  have hx0 : 0 < x := by linarith
  have h := norm_deriv_RM_le 1 (by linarith : (1:ℝ)/2 < α) hα1 hx0
  simp only [Nat.cast_one] at h
  unfold dRx; refine h.trans ?_
  have hG2 : Real.Gamma (α * (1 + 1 + 0)) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  have hG3 : Real.Gamma (α * (1 + 1 + 1)) ≤ 2 := Gamma_le_two_of_mem ⟨by linarith, by linarith⟩
  have hG4 : Real.Gamma (α * (1 + 1 + 2)) ≤ 6 := Gamma_le_six_of_mem ⟨by linarith, by linarith⟩
  have hG2p := Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 0))
  have hG3p := Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 1))
  have hG4p := Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 2))
  set c := -Real.cos (π * α) with hcdef
  set S2 := |Real.sin ((1 + 1) * π * α)|
  set S1 := |Real.sin (1 * π * α)|
  have hS2 : S2 ≤ 1 := Real.abs_sin_le_one _
  have hS1 : S1 ≤ 1 := Real.abs_sin_le_one _
  have hS20 : 0 ≤ S2 := abs_nonneg _
  have hS10 : 0 ≤ S1 := abs_nonneg _
  have hx34 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx (by norm_num)
  have hx35 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ hx (by norm_num)
  have ha0 : a0 α 1 x ≤ 12 / x ^ 3 := by
    unfold a0; push_cast
    have t1 : 1 * x * S2 / (c * x ^ (1 + 3)) ≤ 2 / x ^ 3 := by
      refine (div_bound hx0 hc (by positivity)).trans ?_
      rw [show 2 * (1 * x * S2) / x ^ (1 + 3) = 2 * S2 / x ^ 3 by field_simp; ring]
      gcongr; linarith
    have t2 : S2 / (c * x ^ (1 + 2)) ≤ 2 / x ^ 3 := by
      refine (div_bound hx0 hc hS20).trans ?_
      rw [show (1 + 2 : ℕ) = 3 by norm_num]; gcongr; linarith
    have t3 : 2 * x ^ 2 * S2 / (c ^ 2 * x ^ (1 + 4)) ≤ 8 / x ^ 3 := by
      refine (div_bound2 hx0 hc (by positivity)).trans ?_
      rw [show 4 * (2 * x ^ 2 * S2) / x ^ (1 + 4) = 8 * S2 / x ^ 3 by field_simp; ring]
      gcongr; linarith
    have : 12 / x ^ 3 = 2 / x ^ 3 + 2 / x ^ 3 + 8 / x ^ 3 := by ring
    rw [this]; exact add_le_add (add_le_add t1 t2) t3
  have ha1 : a1 α 1 x ≤ 18 / x ^ 3 := by
    unfold a1; push_cast
    have t1 : 1 * S1 / (c * x ^ (1 + 3)) ≤ 2 / x ^ 3 := by
      refine (div_bound hx0 hc (by positivity)).trans ?_
      rw [show 2 * (1 * S1) / x ^ (1 + 3) = 2 * S1 / x ^ 4 by norm_num]
      calc 2 * S1 / x ^ 4 ≤ 2 / x ^ 4 := by gcongr; linarith
        _ ≤ 2 / x ^ 3 := by gcongr
    have t2 : 2 * x * (c * S2 + S1) / (c ^ 2 * x ^ (1 + 4)) ≤ 16 / x ^ 3 := by
      refine (div_bound2 hx0 hc (by positivity)).trans ?_
      have : c * S2 + S1 ≤ 2 := by nlinarith
      have hcs : 0 ≤ c * S2 + S1 := by positivity
      rw [show 4 * (2 * x * (c * S2 + S1)) / x ^ (1 + 4) = 8 * (c * S2 + S1) / x ^ 4 by
        field_simp; ring]
      calc 8 * (c * S2 + S1) / x ^ 4 ≤ 16 / x ^ 4 := by gcongr; linarith
        _ ≤ 16 / x ^ 3 := by gcongr
    have : 18 / x ^ 3 = 2 / x ^ 3 + 16 / x ^ 3 := by ring
    rw [this]; exact add_le_add t1 t2
  have ha2 : a2 α 1 x ≤ 8 / x ^ 3 := by
    unfold a2; push_cast
    refine (div_bound2 hx0 hc (by positivity)).trans ?_
    have : c * S1 ≤ 1 := by nlinarith
    have : 0 ≤ c * S1 := by positivity
    rw [show 4 * (2 * c * S1) / x ^ (1 + 4) = 8 * (c * S1) / x ^ 5 by ring_nf]
    calc 8 * (c * S1) / x ^ 5 ≤ 8 / x ^ 5 := by gcongr; linarith
      _ ≤ 8 / x ^ 3 := by gcongr
  have ha00 : 0 ≤ a0 α 1 x := by unfold a0; positivity
  have ha10 : 0 ≤ a1 α 1 x := by unfold a1; positivity
  have ha20 : 0 ≤ a2 α 1 x := by unfold a2; positivity
  have hπ3 : 3 ≤ π := Real.pi_gt_three.le
  have hsum : a0 α 1 x * Real.Gamma (α * (1 + 1 + 0)) + a1 α 1 x * Real.Gamma (α * (1 + 1 + 1)) +
      a2 α 1 x * Real.Gamma (α * (1 + 1 + 2)) ≤ 96 / x ^ 3 := by
    have e1 := mul_le_mul ha0 hG2 hG2p.le (by positivity)
    have e2 := mul_le_mul ha1 hG3 hG3p.le (by positivity)
    have e3 := mul_le_mul ha2 hG4 hG4p.le (by positivity)
    have : 96 / x ^ 3 = 12 / x ^ 3 * 1 + 18 / x ^ 3 * 2 + 8 / x ^ 3 * 6 := by ring
    rw [this]; linarith
  calc _ ≤ (96 / x ^ 3) / π := by gcongr
    _ ≤ 32 / x ^ 3 := by
      rw [div_le_iff₀ Real.pi_pos, div_mul_eq_mul_div]
      gcongr; linarith

lemma Lk_nonneg (α : ℝ) (M k : ℕ) : 0 ≤ Lk α M k :=
  setIntegral_nonneg measurableSet_Ioi fun r hr => by
    unfold gk; have : (0:ℝ) < r := hr; positivity

/-- `‖∂_α R‖ ≤ 450/x²`. -/
theorem norm_dRa_le {α x : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) (hx : 100 ≤ x) :
    ‖dRa α x‖ ≤ 450 / x ^ 2 := by
  obtain ⟨hc, hc1, hs0, -⟩ := trig_bounds hα hα1
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h := norm_integral_dαRMint_le 1 (by linarith : (1:ℝ)/2 < α) hα1 hx0
  simp only [Nat.cast_one] at h
  have hG2 : Real.Gamma (α * (1 + 1 + 0)) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  have hG3 : Real.Gamma (α * (1 + 1 + 1)) ≤ 2 := Gamma_le_two_of_mem ⟨by linarith, by linarith⟩
  have hG4 : Real.Gamma (α * (1 + 1 + 2)) ≤ 6 := Gamma_le_six_of_mem ⟨by linarith, by linarith⟩
  have hG2p := (Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 0))).le
  have hG3p := (Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 1))).le
  have hG4p := (Real.Gamma_pos_of_pos (by linarith : 0 < α * (1 + 1 + 2))).le
  have hL0 := Lk_le_125 hα hα1.le (k := 0) (by norm_num)
  have hL1 := Lk_le_125 hα hα1.le (k := 1) (by norm_num)
  have hL2 := Lk_le_125 hα hα1.le (k := 2) (by norm_num)
  have hL3 := Lk_le_125 hα hα1.le (k := 3) (by norm_num)
  have hL0p := Lk_nonneg α 1 0
  have hL1p := Lk_nonneg α 1 1
  have hL2p := Lk_nonneg α 1 2
  have hL3p := Lk_nonneg α 1 3
  set c := -Real.cos (π * α) with hcdef
  set S2 := |Real.sin ((1 + 1) * π * α)|
  set S1 := |Real.sin (1 * π * α)|
  set D2 := |(1 + 1) * π * Real.cos ((1 + 1) * π * α)|
  set D1 := |1 * π * Real.cos (1 * π * α)|
  set s := Real.sin (π * α)
  have hπ4 := Real.pi_le_four
  have hπ0 := Real.pi_pos
  have hS2 : S2 ≤ 1 := Real.abs_sin_le_one _
  have hS1 : S1 ≤ 1 := Real.abs_sin_le_one _
  have hS20 : 0 ≤ S2 := abs_nonneg _
  have hS10 : 0 ≤ S1 := abs_nonneg _
  have hD2 : D2 ≤ 8 := by
    simp only [D2]; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (1 + 1) * π)]
    have := Real.abs_cos_le_one ((1 + 1) * π * α)
    nlinarith [abs_nonneg (Real.cos ((1 + 1) * π * α))]
  have hD1 : D1 ≤ 4 := by
    simp only [D1]; rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 * π)]
    have := Real.abs_cos_le_one (1 * π * α)
    nlinarith [abs_nonneg (Real.cos (1 * π * α))]
  have hD20 : 0 ≤ D2 := abs_nonneg _
  have hD10 : 0 ≤ D1 := abs_nonneg _
  have hs1 : s ≤ 1 := Real.sin_le_one _
  have hc0 : 0 ≤ c := by linarith
  -- first numerator
  have hN1 : (1 + 1) * (x * S2 * Lk α 1 0 + S1 * Lk α 1 1) +
      x * D2 * Real.Gamma (α * (1 + 1 + 0)) + S1 * Lk α 1 1 +
      D1 * Real.Gamma (α * (1 + 1 + 1)) ≤ 641 * x := by
    have p1 : x * S2 * Lk α 1 0 ≤ x * 1 * 125 := by gcongr
    have p2 : S1 * Lk α 1 1 ≤ 1 * 125 := by gcongr
    have p3 : x * D2 * Real.Gamma (α * (1 + 1 + 0)) ≤ x * 8 * 1 := by gcongr
    have p4 : D1 * Real.Gamma (α * (1 + 1 + 1)) ≤ 4 * 2 := by gcongr
    linarith
  have hN2 : x * S2 * (2 * Lk α 1 2 + 2 * x * c * Lk α 1 1 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1))) +
      S1 * (2 * Lk α 1 3 + 2 * x * c * Lk α 1 2 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2))) ≤ 274 * x ^ 2 := by
    have hπs : π * s ≤ 4 := by nlinarith
    have hπs0 : 0 ≤ π * s := by positivity
    have q1 : 2 * x * c * Lk α 1 1 ≤ 2 * x * 1 * 125 := by gcongr
    have q2 : 2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1)) ≤ 2 * x * 4 * 2 := by gcongr
    have q3 : 2 * x * c * Lk α 1 2 ≤ 2 * x * 1 * 125 := by gcongr
    have q4 : 2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2)) ≤ 2 * x * 4 * 6 := by gcongr
    have A : 2 * Lk α 1 2 + 2 * x * c * Lk α 1 1 + 2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1))
        ≤ 250 + 266 * x := by linarith
    have B : 2 * Lk α 1 3 + 2 * x * c * Lk α 1 2 + 2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2))
        ≤ 250 + 298 * x := by linarith
    have A0 : 0 ≤ 2 * Lk α 1 2 + 2 * x * c * Lk α 1 1 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1)) := by positivity
    have B0 : 0 ≤ 2 * Lk α 1 3 + 2 * x * c * Lk α 1 2 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2)) := by positivity
    have r1 : x * S2 * (2 * Lk α 1 2 + 2 * x * c * Lk α 1 1 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1))) ≤ x * 1 * (250 + 266 * x) := by gcongr
    have r2 : S1 * (2 * Lk α 1 3 + 2 * x * c * Lk α 1 2 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2))) ≤ 1 * (250 + 298 * x) := by gcongr
    nlinarith
  have hN10 : 0 ≤ (1 + 1) * (x * S2 * Lk α 1 0 + S1 * Lk α 1 1) +
      x * D2 * Real.Gamma (α * (1 + 1 + 0)) + S1 * Lk α 1 1 +
      D1 * Real.Gamma (α * (1 + 1 + 1)) := by positivity
  have hN20 : 0 ≤ x * S2 * (2 * Lk α 1 2 + 2 * x * c * Lk α 1 1 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 1))) +
      S1 * (2 * Lk α 1 3 + 2 * x * c * Lk α 1 2 +
        2 * x * (π * s) * Real.Gamma (α * (1 + 1 + 2))) := by positivity
  have hT1 := (div_bound (n := 1 + 2) hx0 hc hN10).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1 (by norm_num : (0:ℝ) ≤ 2))
      (by positivity))
  have hT2 := (div_bound2 (n := 1 + 4) hx0 hc hN20).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (by norm_num : (0:ℝ) ≤ 4))
      (by positivity))
  have e1 : 2 * (641 * x) / x ^ (1 + 2) = 1282 / x ^ 2 := by field_simp; ring
  have e2 : 4 * (274 * x ^ 2) / x ^ (1 + 4) = 1096 / x ^ 3 := by field_simp; ring
  rw [e1] at hT1; rw [e2] at hT2
  have e3 : 1096 / x ^ 3 ≤ 11 / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hx0 2]
  have hI : ‖∫ r in Ioi (0:ℝ), dαRMint α x 1 r‖ ≤ 1293 / x ^ 2 := by
    refine h.trans ?_
    have : 1293 / x ^ 2 = 1282 / x ^ 2 + 11 / x ^ 2 := by ring
    rw [this]; linarith
  unfold dRa
  rw [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hπ0.le]
  calc π⁻¹ * ‖∫ r in Ioi (0:ℝ), dαRMint α x 1 r‖ ≤ π⁻¹ * (1293 / x ^ 2) := by gcongr
    _ ≤ 450 / x ^ 2 := by
      rw [inv_mul_le_iff₀ hπ0, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [Real.pi_gt_three]

/-- the `x`-derivative of `δ`. -/
noncomputable def ddx (α x : ℝ) : ℂ :=
  -(dRx α x) * ((Real.Gamma (1 - α) : ℝ) : ℂ) * zc x + -(RM α x 1) * ((Real.Gamma (1 - α) : ℝ) : ℂ) * (-I)

/-- the `α`-derivative of `δ`. -/
noncomputable def dda (α x : ℝ) : ℂ :=
  (-(dRa α x) * ((Real.Gamma (1 - α) : ℝ) : ℂ) +
    -(RM α x 1) * ((deriv Real.Gamma (1 - α) * -1 : ℝ) : ℂ)) * zc x

theorem hasDerivAt_delta_x {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    HasDerivAt (fun x => delta α x) (ddx α x) x := by
  have h1 := ((hasDerivAt_RM 1 hα hα1 hx).neg.mul_const
    ((Real.Gamma (1 - α) : ℝ) : ℂ)).mul (hasDerivAt_z x)
  exact h1

theorem hasDerivAt_delta_a {α x : ℝ} (hα : 1/2 < α) (hα1 : α < 1) (hx : 0 < x) :
    HasDerivAt (fun α => delta α x) (dda α x) α := by
  have hG : HasDerivAt (fun a => Real.Gamma (1 - a)) (deriv Real.Gamma (1 - α) * -1) α := by
    have h := (differentiableAt_Gamma_pos (by linarith : 0 < 1 - α)).hasDerivAt
    have h2 : HasDerivAt (fun a : ℝ => 1 - a) (-1) α := by
      simpa using (hasDerivAt_id α).const_sub 1
    exact h.comp α h2
  have h1 := (((hasDerivAt_RM_alpha 1 hα hα1 hx).neg.mul hG.ofReal_comp).mul_const (zc x))
  exact h1

lemma Gamma_one_sub_le {α : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) :
    Real.Gamma (1 - α) ≤ 1 / (1 - α) := Gamma_le_inv (by linarith) (by linarith)

/-- `‖∂_x δ‖ ≤ 40/(εx²)`. -/
theorem norm_ddx_le {α x : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) (hx : 1 ≤ x) :
    ‖ddx α x‖ ≤ 40 / ((1 - α) * x ^ 2) := by
  have hx0 : 0 < x := by linarith
  have he : 0 < 1 - α := by linarith
  have hG := Gamma_one_sub_le hα hα1
  have hGp := Gamma_one_sub_pos hα1
  have h1 := norm_dRx_le hα hα1 hx
  have h2 := norm_RM1_le hα hα1 hx
  unfold ddx
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hGp.le, norm_zc hx0,
    norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hGp.le,
    Complex.norm_I, mul_one]
  calc ‖dRx α x‖ * Real.Gamma (1 - α) * x + ‖RM α x 1‖ * Real.Gamma (1 - α)
      ≤ 32 / x ^ 3 * (1 / (1 - α)) * x + 6 * (1 - α) / x ^ 2 * (1 / (1 - α)) := by gcongr
    _ = (32 + 6 * (1 - α)) / ((1 - α) * x ^ 2) := by field_simp
    _ ≤ 40 / ((1 - α) * x ^ 2) := by gcongr; linarith

/-- `‖∂_α δ‖ ≤ 500/(εx)`. -/
theorem norm_dda_le {α x : ℝ} (hα : 0.99 ≤ α) (hα1 : α < 1) (hx : 100 ≤ x) :
    ‖dda α x‖ ≤ 500 / ((1 - α) * x) := by
  have hx0 : 0 < x := by linarith
  have he : 0 < 1 - α := by linarith
  have hG := Gamma_one_sub_le hα hα1
  have hGp := Gamma_one_sub_pos hα1
  have h1 := norm_dRa_le hα hα1 hx
  have h2 := norm_RM1_le hα hα1 (by linarith : (1:ℝ) ≤ x)
  have h3 := abs_deriv_Gamma_le he (by linarith : 1 - α ≤ 1 / 2)
  have h3' : |deriv Real.Gamma (1 - α)| ≤ 5 / (1 - α) ^ 2 := by
    refine h3.trans ?_
    rw [div_add_div _ _ he.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos he 2, pow_pos he 3]
  unfold dda
  rw [norm_mul, norm_zc hx0]
  have h4 : ‖-(dRa α x) * ((Real.Gamma (1 - α) : ℝ) : ℂ) +
      -(RM α x 1) * ((deriv Real.Gamma (1 - α) * -1 : ℝ) : ℂ)‖ ≤
      450 / x ^ 2 * (1 / (1 - α)) + 6 * (1 - α) / x ^ 2 * (5 / (1 - α) ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hGp.le, Real.norm_eq_abs, abs_mul, abs_neg, abs_one, mul_one]
    gcongr
  calc _ ≤ (450 / x ^ 2 * (1 / (1 - α)) + 6 * (1 - α) / x ^ 2 * (5 / (1 - α) ^ 2)) * x := by gcongr
    _ = 480 / ((1 - α) * x) := by field_simp; ring
    _ ≤ 500 / ((1 - α) * x) := by gcongr; norm_num

end PaperVerify.MLTail
