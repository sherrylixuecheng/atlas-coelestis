import PaperVerify.MLZerosDelta
import PaperVerify.MLZerosMoments
import PaperVerify.MLZerosDerivAlpha
import Mathlib.Analysis.Convex.Deriv

/-! # Crude Gamma-function bounds used in prop:tail

* `Gamma_le_of_mem_Icc_one_four/six`, `Gamma_le_two_half`: convexity bounds;
* `abs_deriv_Gamma_le`: `|Γ'(t)| ≤ 4/t + 1/t²` for `0 < t ≤ 1/2` (convexity slopes at `t+1`);
* `Lk_le_crude`: `∫e^{-r}r^{p-1}|log r| ≤ Γ(p+1) + (2/p)Γ(p/2)`. -/

open Real MeasureTheory Set Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

lemma Gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4:ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_three]; norm_num

lemma Gamma_six : Real.Gamma 6 = 120 := by
  rw [show (6:ℝ) = 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    show (5:ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_four]; norm_num

lemma Gamma_le_six_of_mem {a : ℝ} (ha : a ∈ Icc (1:ℝ) 4) : Real.Gamma a ≤ 6 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show (4:ℝ) ∈ Ioi 0 by norm_num) ha
  rwa [Real.Gamma_one, Gamma_four, max_eq_right (by norm_num : (1:ℝ) ≤ 6)] at h

lemma Gamma_le_120_of_mem {a : ℝ} (ha : a ∈ Icc (1:ℝ) 6) : Real.Gamma a ≤ 120 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (show (1:ℝ) ∈ Ioi 0 by norm_num)
    (show (6:ℝ) ∈ Ioi 0 by norm_num) ha
  rwa [Real.Gamma_one, Gamma_six, max_eq_right (by norm_num : (1:ℝ) ≤ 120)] at h

lemma sqrt_pi_le_two : Real.sqrt π ≤ 2 := by
  rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt Real.pi_le_four

lemma Gamma_le_two_half {a : ℝ} (ha : a ∈ Icc (1/2:ℝ) 3) : Real.Gamma a ≤ 2 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc (show (1/2:ℝ) ∈ Ioi 0 by norm_num)
    (show (3:ℝ) ∈ Ioi 0 by norm_num) ha
  rw [Real.Gamma_one_half_eq, Gamma_three] at h
  exact h.trans (max_le sqrt_pi_le_two le_rfl)

lemma differentiableAt_Gamma_pos {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ Real.Gamma t :=
  Real.differentiableAt_Gamma fun m => by
    intro h; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith

/-- `Γ'(t) = Γ'(t+1)/t - Γ(t+1)/t²`. -/
lemma deriv_Gamma_eq {t : ℝ} (ht : 0 < t) :
    deriv Real.Gamma t = deriv Real.Gamma (t + 1) / t - Real.Gamma (t + 1) / t ^ 2 := by
  have h1 : HasDerivAt (fun s => Real.Gamma (s + 1)) (deriv Real.Gamma (t + 1)) t := by
    have := (differentiableAt_Gamma_pos (by linarith : 0 < t + 1)).hasDerivAt
    exact this.comp_add_const t 1
  have h2 := h1.div (hasDerivAt_id t) ht.ne'
  have heq : (fun s => Real.Gamma (s + 1) / id s) =ᶠ[nhds t] Real.Gamma := by
    filter_upwards [lt_mem_nhds ht] with s hs
    simp only [id]; rw [Real.Gamma_add_one hs.ne']; field_simp
  have := (h2.congr_of_eventuallyEq heq.symm).deriv
  rw [this]; simp only [id, mul_one]; field_simp

/-- `|Γ'(t+1)| ≤ 4` for `0 < t ≤ 1/2`. -/
lemma abs_deriv_Gamma_succ_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    |deriv Real.Gamma (t + 1)| ≤ 4 := by
  have hd := differentiableAt_Gamma_pos (by linarith : 0 < t + 1)
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < t + 1)
  have hG1 : Real.Gamma (t + 1) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  have up := Real.convexOn_Gamma.deriv_le_slope (x := t + 1) (y := 2) (by simp; linarith)
    (by norm_num) (by linarith) hd
  have lo := Real.convexOn_Gamma.slope_le_deriv (x := 1 / 2) (y := t + 1) (by norm_num)
    (by simp; linarith) (by linarith) hd
  rw [slope_def_field, Real.Gamma_two] at up
  rw [slope_def_field, Real.Gamma_one_half_eq] at lo
  have hs := sqrt_pi_le_two
  have hs0 := Real.sqrt_nonneg π
  rw [abs_le]; constructor
  · have : -4 ≤ (Real.Gamma (t + 1) - Real.sqrt π) / (t + 1 - 1 / 2) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  · have : (1 - Real.Gamma (t + 1)) / (2 - (t + 1)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

/-- `|Γ'(t)| ≤ 4/t + 1/t²` for `0 < t ≤ 1/2`. -/
theorem abs_deriv_Gamma_le {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    |deriv Real.Gamma t| ≤ 4 / t + 1 / t ^ 2 := by
  rw [deriv_Gamma_eq ht]
  have h1 := abs_deriv_Gamma_succ_le ht ht2
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < t + 1)
  have hG1 : Real.Gamma (t + 1) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos ht]; gcongr
  · rw [abs_div, abs_of_pos hG, abs_of_pos (by positivity)]; gcongr

lemma Gamma_le_inv {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : Real.Gamma t ≤ 1 / t := by
  have h := Real.Gamma_add_one ht.ne'
  have hG1 : Real.Gamma (t + 1) ≤ 1 := Gamma_le_one_of_mem ⟨by linarith, by linarith⟩
  rw [le_div_iff₀ ht]; nlinarith

/-- crude bound for the logarithmic moments. -/
theorem log_moment_le {p : ℝ} (hp : 0 < p) :
    ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| ≤
      Real.Gamma (p + 1) + 2 / p * Real.Gamma (p / 2) := by
  have hI1 := Real.GammaIntegral_convergent (by linarith : 0 < p + 1)
  have hI2 := Real.GammaIntegral_convergent (by positivity : 0 < p / 2)
  have hint : IntegrableOn (fun r => Real.exp (-r) * r ^ (p + 1 - 1) +
      2 / p * (Real.exp (-r) * r ^ (p / 2 - 1))) (Ioi 0) := hI1.add (hI2.const_mul _)
  have hle : ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| ≤
      ∫ r in Ioi (0:ℝ), (Real.exp (-r) * r ^ (p + 1 - 1) +
        2 / p * (Real.exp (-r) * r ^ (p / 2 - 1))) := by
    refine setIntegral_mono_on ?_ hint measurableSet_Ioi fun r hr => ?_
    · refine (integrableOn_exp_rpow_log hp).norm.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    · have hr0 : (0:ℝ) < r := hr
      have hl := abs_log_le hp hr0
      have e1 : r ^ (p - 1) * r = r ^ (p + 1 - 1) := by
        rw [← Real.rpow_add_one hr0.ne']; ring_nf
      have e2 : r ^ (p - 1) * r ^ (-(p / 2)) = r ^ (p / 2 - 1) := by
        rw [← Real.rpow_add hr0]; ring_nf
      have hpos : 0 ≤ Real.exp (-r) * r ^ (p - 1) := by positivity
      calc Real.exp (-r) * r ^ (p - 1) * |Real.log r|
          ≤ Real.exp (-r) * r ^ (p - 1) * (r + 2 / p * r ^ (-(p / 2))) := by gcongr
        _ = Real.exp (-r) * (r ^ (p - 1) * r) +
            2 / p * (Real.exp (-r) * (r ^ (p - 1) * r ^ (-(p / 2)))) := by ring
        _ = _ := by rw [e1, e2]
  refine hle.trans (le_of_eq ?_)
  rw [integral_add hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
    ← Real.Gamma_eq_integral (by linarith), ← Real.Gamma_eq_integral (by positivity)]

/-- `L_k ≤ 125` for `0.99 ≤ α ≤ 1`, `M = 1`, `k ≤ 3`. -/
theorem Lk_le_125 {α : ℝ} (hα : 0.99 ≤ α) (hα1 : α ≤ 1) {k : ℕ} (hk : k ≤ 3) :
    Lk α 1 k ≤ 125 := by
  set p := α * ((1:ℕ) + 1 + k) with hp
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hp1 : 1.98 ≤ p := by rw [hp]; push_cast; nlinarith
  have hp2 : p ≤ 5 := by rw [hp]; push_cast; nlinarith
  have h := log_moment_le (p := p) (by linarith)
  have e : Lk α 1 k = ∫ r in Ioi (0:ℝ), Real.exp (-r) * r ^ (p - 1) * |Real.log r| := by
    unfold Lk gk; rfl
  rw [e]
  refine h.trans ?_
  have g1 := Gamma_le_120_of_mem (a := p + 1) ⟨by linarith, by linarith⟩
  have g2 := Gamma_le_two_half (a := p / 2) ⟨by linarith, by linarith⟩
  have : 2 / p ≤ 2 / 1.98 := by gcongr
  have g20 : 0 ≤ Real.Gamma (p / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  nlinarith
