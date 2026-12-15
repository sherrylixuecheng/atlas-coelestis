import PaperVerify.MLCemyMid

/-! # ML zeros paper: Proposition prop:cap (a), proved

For `1/2 < α < 1`, `x > 0`, put `t = x^{1/α}`, `s₁ = sin(π/(2α))`. From the Hankel
representation `E_α(-ix) = α⁻¹ e^w - (sin πα/π) ∫₀^∞ F`:

* `Im ∫ F > 0` (`J_pos`) and `Re ∫ F > 0` (`re_int_pos`: `Re(z/D) = -2x² r^α cos(πα)/|D|² > 0`);
* `Im e^w = -e^{t cos θ} sin(t s₁)`, `Re e^w = e^{t cos θ} cos(t s₁)`.

Hence `Im E < 0` if `t s₁ ≤ π` and `Re E < 0` if `π/2 ≤ t s₁ ≤ 3π/2`; so `E_α(-ix) ≠ 0` whenever
`x^{1/α} sin(π/(2α)) ≤ 3π/2` (`no_zero_of_phase`). For `3/5 ≤ α < 1`, `x ≤ 3` this phase is
`≤ 4.51 < 3π/2` (`phase_le`), which is prop:cap (a) (`cap_a`). -/

open Complex Real Set MeasureTheory Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma re_Fh (α x r : ℝ) (hQ : 0 < Qc α x (Real.cos (π * α)) r) :
    (Fh α x r).re = Real.exp (-r) * r ^ (α - 1) *
      (-(2 * x ^ 2 * r ^ α * Real.cos (π * α)) / Qc α x (Real.cos (π * α)) r) := by
  unfold Fh
  rw [Complex.re_ofReal_mul, Complex.div_re, normSq_Dr, (Dr_re_im α x r).2]
  simp only
  field_simp
  ring

/-- `Re ∫₀^∞ F > 0` -/
theorem re_int_pos {α x : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hx : 0 < x) :
    0 < (∫ r in Ioi (0:ℝ), Fh α x r).re := by
  have hc0 := cos_neg_of hα hα1
  have hc : Real.cos (π * α) ≠ 0 := (by linarith : Real.cos (π * α) < 0).ne
  have hs := sin_pos_of hα hα1
  have hc1 : Real.cos (π * α) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π * α)]
  have hF := integrable_Fh (by linarith) hx hc hc1
  have hI := integral_re hF
  simp only [RCLike.re_eq_complex_re] at hI
  rw [← hI]
  have hpos : ∀ r : ℝ, 0 < r → 0 < (Fh α x r).re := fun r hr => by
    have hQ := Qc_pos (α := α) hx hc hc1 r
    rw [re_Fh α x r hQ]
    have := Real.rpow_pos_of_pos hr (α - 1)
    have := Real.rpow_pos_of_pos hr α
    have : 0 < -(2 * x ^ 2 * r ^ α * Real.cos (π * α)) := by
      have : 0 < 2 * x ^ 2 * r ^ α := by positivity
      nlinarith
    positivity
  have hre : IntegrableOn (fun r => (Fh α x r).re) (Ioi 0) := hF.re
  have hmono : ∫ r in Ioo (0:ℝ) 1, (Fh α x r).re ≤ ∫ r in Ioi (0:ℝ), (Fh α x r).re :=
    setIntegral_mono_set hre ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun r hr => (hpos r hr).le)) (Eventually.of_forall Ioo_subset_Ioi_self)
  refine lt_of_lt_of_le ?_ hmono
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun r hr => hpos r hr.1) one_pos
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hre.mono_set Ioc_subset_Ioi_self

/-- `Re E_α(-ix) = α⁻¹ e^{t cos θ} cos(t s₁) - (sin πα/π) Re ∫ F` -/
theorem re_ml {α x : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hx : 0 < x) :
    (PaperVerify.Fractional.mittagLeffler α 1 (zc x)).re =
      1 / α * (Real.exp (x ^ (1 / α) * Real.cos (π / (2 * α))) *
        Real.cos (-(x ^ (1 / α) * Real.sin (π / (2 * α))))) -
      Real.sin (π * α) / π * (∫ r in Ioi (0:ℝ), Fh α x r).re := by
  have h := hankel_rep hα hα1 hx
  simp only [zc]
  rw [h]
  have e1 : (1 / α : ℂ) = ((1 / α : ℝ) : ℂ) := by push_cast; ring
  have hF : (∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r)) =
      ∫ r in Ioi (0:ℝ), Fh α x r := rfl
  rw [hF, e1, Complex.add_re, Complex.re_ofReal_mul, neg_mul, Complex.neg_re, Complex.re_ofReal_mul,
    Complex.exp_re, re_wexp, im_wexp]
  ring

/-- **no zero** when `x^{1/α} sin(π/(2α)) ≤ 3π/2` -/
theorem no_zero_of_phase {α x : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hx : 0 < x)
    (hph : x ^ (1 / α) * Real.sin (π / (2 * α)) ≤ 3 * π / 2) : ¬ Zml α x := by
  intro hz
  unfold Zml at hz
  have hp := Real.pi_pos
  have hc : Real.cos (π * α) ≠ 0 := (by linarith [cos_neg_of hα hα1] : Real.cos (π * α) < 0).ne
  have hs := sin_pos_of hα hα1
  have hc1 : Real.cos (π * α) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π * α)]
  set t := x ^ (1 / α)
  set s₁ := Real.sin (π / (2 * α))
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  have hs₁ : 0 ≤ s₁ := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hts : 0 ≤ t * s₁ := mul_nonneg ht.le hs₁
  have hex := Real.exp_pos (t * Real.cos (π / (2 * α)))
  rcases le_or_gt (t * s₁) π with h1 | h1
  · -- `Im E < 0`
    have him := im_ml hα hα1 hx
    rw [hz, Complex.zero_im] at him
    have hJ := J_pos (by linarith : (0:ℝ) < α) hx hc hc1
    have hsin : Real.sin (-(t * s₁)) ≤ 0 := by
      rw [Real.sin_neg]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi hts h1]
    have a1 : 1 / α * (Real.exp (t * Real.cos (π / (2 * α))) * Real.sin (-(t * s₁))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hex.le hsin)
    have a2 : 0 < Real.sin (π * α) / π * (x * ∫ r in Ioi 0, gI α x (Real.cos (π * α)) r) := by
      positivity
    linarith
  · -- `Re E < 0`
    have hre := re_ml hα hα1 hx
    rw [hz, Complex.zero_re] at hre
    have hR := re_int_pos hα hα1 hx
    have hcos : Real.cos (-(t * s₁)) ≤ 0 := by
      rw [Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    have a1 : 1 / α * (Real.exp (t * Real.cos (π / (2 * α))) * Real.cos (-(t * s₁))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hex.le hcos)
    have a2 : 0 < Real.sin (π * α) / π * (∫ r in Ioi (0:ℝ), Fh α x r).re := by positivity
    linarith

lemma rpow_bound_aux {y b : ℝ} {n : ℕ} (hn : n ≠ 0) (hy : 0 ≤ y) (hb : 0 ≤ b) (h : y ^ n ≤ b ^ n) :
    y ≤ b := le_of_pow_le_pow_left₀ hn hb h

/-- the phase `x^{1/α} sin(π/(2α)) ≤ 4.51` for `3/5 ≤ α < 1`, `0 < x ≤ 3` -/
theorem phase_le {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) (hx3 : x ≤ 3) :
    x ^ (1 / α) * Real.sin (π / (2 * α)) ≤ 4.51 := by
  have hα0 : 0 < α := by linarith
  have hp := Real.pi_pos
  set β := 1 / α with hβ
  have hβ1 : 1 < β := by rw [hβ, lt_div_iff₀ hα0]; linarith
  have hβ53 : β ≤ 5 / 3 := by rw [hβ, div_le_iff₀ hα0]; linarith
  have hθ : π / (2 * α) = π - (π - π * β / 2) := by rw [hβ]; field_simp; ring
  have hsθ : Real.sin (π / (2 * α)) = Real.sin (π - π * β / 2) := by
    rw [hθ, Real.sin_pi_sub]
  have hsin0 : 0 ≤ Real.sin (π / (2 * α)) := by
    rw [hsθ]; apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith
  have ht : x ^ β ≤ 3 ^ β := Real.rpow_le_rpow hx.le hx3 (by linarith)
  have h3pos : (0:ℝ) < 3 := by norm_num
  have mono : ∀ {p q : ℝ}, p ≤ q → (3:ℝ) ^ p ≤ 3 ^ q := fun h =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h
  have c43 : (3:ℝ) ^ ((4:ℝ) / 3) ≤ 4.4 := by
    apply rpow_bound_aux (n := 3) (by norm_num) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have c32 : (3:ℝ) ^ ((3:ℝ) / 2) ≤ 5.2 := by
    apply rpow_bound_aux (n := 2) (by norm_num) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have c53 : (3:ℝ) ^ ((5:ℝ) / 3) ≤ 6.25 := by
    apply rpow_bound_aux (n := 3) (by norm_num) (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hxβ0 : 0 ≤ x ^ β := Real.rpow_nonneg hx.le _
  rcases le_or_gt β (4 / 3) with hb | hb
  · have := Real.sin_le_one (π / (2 * α))
    have : x ^ β ≤ 4.4 := ht.trans ((mono hb).trans c43)
    nlinarith
  rcases le_or_gt β (3 / 2) with hb2 | hb2
  · have hs : Real.sin (π / (2 * α)) ≤ Real.sqrt 3 / 2 := by
      rw [hsθ, ← Real.sin_pi_div_three]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
    have hq : Real.sqrt 3 ≤ 1.7321 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : x ^ β ≤ 5.2 := ht.trans ((mono hb2).trans c32)
    nlinarith
  · have hs : Real.sin (π / (2 * α)) ≤ Real.sqrt 2 / 2 := by
      rw [hsθ, ← Real.sin_pi_div_four]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
    have hq : Real.sqrt 2 ≤ 1.4143 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : x ^ β ≤ 6.25 := ht.trans ((mono hβ53).trans c53)
    nlinarith

/-- **Proposition prop:cap (a)**: for `3/5 ≤ α < 1` there are no zeros of `E_α(-ix)` with
`0 < x ≤ 3`. -/
theorem cap_a {α x : ℝ} (hα : 3 / 5 ≤ α) (hα1 : α < 1) (hx : 0 < x) (hx3 : x ≤ 3) :
    ¬ Zml α x := by
  refine no_zero_of_phase (by linarith) hα1 hx ((phase_le hα hα1 hx hx3).trans ?_)
  linarith [Real.pi_gt_d4]

/-- **thm:main** with [CEMY] and prop:cap (a) proved: only prop:cap (b) remains. -/
theorem thm_main_capb {capα capx : ℕ → ℝ}
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) :
    let αs := fun k => if k ≤ 400 then capα k else αT k
    let xs := fun k => if k ≤ 400 then capx k else xT k
    (∀ α x, 0 < α → α < 1 → 0 < x → (Zml α x ↔ ∃ k, 1 ≤ k ∧ α = αs k ∧ x = xs k)) ∧
      ∀ k, 1 ≤ k → αs k < αs (k + 1) :=
  thm_main_noCEMY (fun α x hα hα1 hx hx3 => cap_a hα hα1 hx hx3) hcapb hzcap hmcap hjoin

end PaperVerify.MLTail
