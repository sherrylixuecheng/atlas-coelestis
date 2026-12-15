import PaperVerify.MLTailMain
import PaperVerify.Hankel.Positive

/-! # ML zeros paper: the part `0 < α ≤ 1/2` of [CEMY, Prop. 2.5(i)]

* `ml_even_odd` (Berberan-Santos): `E_α(-ix) = E_{2α}(-x²) - ix E_{2α,1+α}(-x²)`;
* `re_ml_zc`: `Re E_α(-ix) = E_{2α}(-x²)`;
* `cemy_small`: for `0 < α ≤ 1/2` and `x > 0`, `E_α(-ix) ≠ 0`, because
  `E_{2α}(-x²) > 0` (`Hankel.pos_ER_shift`, from Pollard's representation, for `2α < 1`;
  `E_1(-x²) = e^{-x²}` for `α = 1/2`).
* `thm_main'`: `thm_main` with the CEMY input needed only for `1/2 < α ≤ 3/5`. -/

open Complex Real Set

namespace PaperVerify.MLTail

open PaperVerify.Fractional

lemma coeff_even (α : ℝ) (z : ℂ) (m : ℕ) :
    mlCoeff α 1 (2 * m) * z ^ (2 * m) = mlCoeff (2 * α) 1 m * (z ^ 2) ^ m := by
  have e : α * ((2 * m : ℕ) : ℝ) + 1 = 2 * α * (m : ℝ) + 1 := by push_cast; ring
  simp only [mlCoeff, e, ← pow_mul]

lemma coeff_odd (α : ℝ) (z : ℂ) (m : ℕ) :
    mlCoeff α 1 (2 * m + 1) * z ^ (2 * m + 1) = z * (mlCoeff (2 * α) (1 + α) m * (z ^ 2) ^ m) := by
  have e : α * ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * α * (m : ℝ) + (1 + α) := by push_cast; ring
  simp only [mlCoeff, e, ← pow_mul, pow_succ]
  ring

/-- **Berberan-Santos**: `E_α(z) = E_{2α}(z²) + z E_{2α,1+α}(z²)` -/
theorem ml_even_odd {α : ℝ} (hα : 0 < α) (z : ℂ) :
    mittagLeffler α 1 z = mittagLeffler (2 * α) 1 (z ^ 2) + z * mittagLeffler (2 * α) (1 + α) (z ^ 2) := by
  have he := coeff_even α z
  have ho := coeff_odd α z
  have se : Summable fun m : ℕ => mlCoeff α 1 (2 * m) * z ^ (2 * m) := by
    simp only [he]; exact summable_mlCoeff_mul_pow (by linarith) one_pos _
  have so : Summable fun m : ℕ => mlCoeff α 1 (2 * m + 1) * z ^ (2 * m + 1) := by
    simp only [ho]; exact (summable_mlCoeff_mul_pow (by linarith) (by linarith) _).mul_left z
  have key := tsum_even_add_odd (f := fun n : ℕ => mlCoeff α 1 n * z ^ n) se so
  simp only [he, ho, tsum_mul_left] at key
  rw [mittagLeffler_eq_tsum α 1 z, ← key, mittagLeffler_eq_tsum, mittagLeffler_eq_tsum]

lemma zc_sq (x : ℝ) : zc x ^ 2 = ((-(x ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [zc, sq]

/-- `Re E_α(-ix) = E_{2α}(-x²)` -/
theorem re_ml_zc {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (mittagLeffler α 1 (zc x)).re = PaperVerify.Hankel.ER (2 * α) 1 (-(x ^ 2)) := by
  rw [ml_even_odd hα, zc_sq, PaperVerify.Hankel.ML_ofReal_ER, PaperVerify.Hankel.ML_ofReal_ER]
  simp [zc]

/-- `E_{2α}(-x²) > 0` for `0 < α ≤ 1/2` -/
lemma ER_pos_small {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) (x : ℝ) :
    0 < PaperVerify.Hankel.ER (2 * α) 1 (-(x ^ 2)) := by
  rcases hα2.lt_or_eq with hlt | heq
  · rcases eq_or_ne x 0 with rfl | hx
    · have := PaperVerify.Hankel.ML_ofReal_ER (2 * α) 1 0
      simp only [ofReal_zero, mittagLeffler_zero] at this
      have h1 : PaperVerify.Hankel.ER (2 * α) 1 0 = 1 := by
        have := congrArg Complex.re this
        simpa using this.symm
      simp [h1]
    · have ha : 0 < 2 * α := by linarith
      set t : ℝ := (x ^ 2) ^ (1 / (2 * α))
      have hx2 : 0 < x ^ 2 := by positivity
      have ht : 0 < t := Real.rpow_pos_of_pos hx2 _
      have h := PaperVerify.Hankel.pos_ER_shift ha (by linarith) (by linarith : (0:ℝ) < 1 - 2 * α) ht
      have e1 : t ^ (2 * α) = x ^ 2 := by
        simp only [t]; rw [← Real.rpow_mul hx2.le, one_div_mul_cancel ha.ne', Real.rpow_one]
      have e2 : 2 * α + (1 - 2 * α) = 1 := by ring
      rwa [e1, e2] at h
  · subst heq
    have := PaperVerify.Hankel.ML_ofReal_ER (2 * (1 / 2)) 1 (-(x ^ 2))
    rw [show (2:ℝ) * (1 / 2) = 1 by norm_num, mittagLeffler_one_one, ← ofReal_exp] at this
    have h := (Complex.ofReal_injective this).symm
    rw [show (2:ℝ) * (1 / 2) = 1 by norm_num, h]
    exact Real.exp_pos _

/-- **[CEMY, Prop. 2.5(i)] for `0 < α ≤ 1/2`**: `E_α(-ix) ≠ 0` for `x > 0`. -/
theorem cemy_small {α x : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) : ¬ Zml α x := by
  intro h
  unfold Zml at h
  have := re_ml_zc hα x
  rw [h, zero_re] at this
  linarith [ER_pos_small hα hα2 x]

/-- **thm:main** with the CEMY input only for `1/2 < α ≤ 3/5`. -/
theorem thm_main' {capα capx : ℕ → ℝ}
    (hcemy : ∀ α x, 1 / 2 < α → α ≤ 3 / 5 → 0 < x → ¬ Zml α x)
    (hcapa : ∀ α x, 3 / 5 ≤ α → α < 1 → 0 < x → x ≤ 3 → ¬ Zml α x)
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) :
    let αs := fun k => if k ≤ 400 then capα k else αT k
    let xs := fun k => if k ≤ 400 then capx k else xT k
    (∀ α x, 0 < α → α < 1 → 0 < x → (Zml α x ↔ ∃ k, 1 ≤ k ∧ α = αs k ∧ x = xs k)) ∧
      ∀ k, 1 ≤ k → αs k < αs (k + 1) := by
  refine thm_main (fun α x hα hα35 hx => ?_) hcapa hcapb hzcap hmcap hjoin
  rcases le_or_gt α (1 / 2) with h | h
  · exact cemy_small hα h
  · exact hcemy α x h hα35 hx

end PaperVerify.MLTail
