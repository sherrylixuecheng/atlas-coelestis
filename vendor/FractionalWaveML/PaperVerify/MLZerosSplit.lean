/-
  虚轴零点论文 §2.2（Splitting off algebraic terms）中的逐点代数恒等式：
    * 几何恒等式 1/(z-a) = Σ_{j=1}^{M+1} a^{j-1}/z^j + a^{M+1}/(z^{M+1}(z-a))；
    * 对 a = ρe^{iθ}，b = ρe^{-iθ}：a^m - b^m = 2iρ^m sin(mθ)；
    * 被积函数分解（eq:splitM/eq:RM 的逐点形式）：
        z/D = Σ_{m=1}^{M} ρ^{m-1} sin(mθ)/(sin θ · z^m)
              + z^{-M} ρ^M (z sin((M+1)θ) - ρ sin(Mθ)) / (sin θ · D)，  D = (z-a)(z-b)。
  乘以 -(s/π)e^{-r}r^{α-1}（ρ = r^α，θ = πα）并逐项积分，用 Γ(αm) sin(mπα)/π = 1/Γ(1-αm)
  即得论文中的 -L_M 与 R_M。
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex Finset

namespace PaperVerify.MLZeros

/-- 有限几何恒等式。 -/
theorem inv_sub_geom {z a : ℂ} (hz : z ≠ 0) (hza : z - a ≠ 0) (M : ℕ) :
    1 / (z - a) = ∑ j ∈ range (M + 1), a ^ j / z ^ (j + 1) + a ^ (M + 1) / (z ^ (M + 1) * (z - a)) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one]
    field_simp; ring
  | succ M ih =>
    have key : a ^ (M + 1) / (z ^ (M + 1) * (z - a))
        = a ^ (M + 1) / z ^ (M + 1 + 1) + a ^ (M + 1 + 1) / (z ^ (M + 1 + 1) * (z - a)) := by
      field_simp; ring
    rw [ih, key]; simp only [Finset.sum_range_succ]; ring

/-- de Moivre：`(ρe^{iθ})^m - (ρe^{-iθ})^m = 2iρ^m sin(mθ)`。 -/
theorem pow_sub_pow_conj (ρ θ : ℝ) (m : ℕ) :
    ((ρ : ℂ) * Complex.exp (θ * I)) ^ m - ((ρ : ℂ) * Complex.exp (-(θ * I))) ^ m
      = 2 * I * (ρ : ℂ) ^ m * (Real.sin (m * θ) : ℂ) := by
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have e1 : (m : ℂ) * (θ * I) = ((m * θ : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : (m : ℂ) * -(θ * I) = ((-(m * θ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_sin]
  ring

/-- **被积函数分解**（eq:splitM 的逐点形式）。 -/
theorem integrand_split {z : ℂ} {ρ θ : ℝ} (M : ℕ) (hz : z ≠ 0) (hρ : ρ ≠ 0) (hs : Real.sin θ ≠ 0)
    (ha : z - (ρ : ℂ) * Complex.exp (θ * I) ≠ 0) (hb : z - (ρ : ℂ) * Complex.exp (-(θ * I)) ≠ 0) :
    z / ((z - (ρ : ℂ) * Complex.exp (θ * I)) * (z - (ρ : ℂ) * Complex.exp (-(θ * I))))
      = ∑ m ∈ range M, (ρ : ℂ) ^ m * (Real.sin ((m + 1 : ℕ) * θ) : ℂ) / ((Real.sin θ : ℂ) * z ^ (m + 1))
        + (ρ : ℂ) ^ M * (z * (Real.sin ((M + 1 : ℕ) * θ) : ℂ) - ρ * (Real.sin (M * θ) : ℂ))
          / ((Real.sin θ : ℂ) * z ^ M
            * ((z - (ρ : ℂ) * Complex.exp (θ * I)) * (z - (ρ : ℂ) * Complex.exp (-(θ * I))))) := by
  set a := (ρ : ℂ) * Complex.exp (θ * I) with ha_def
  set b := (ρ : ℂ) * Complex.exp (-(θ * I)) with hb_def
  have hsC : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast hs
  have hab : a - b = 2 * I * ρ * (Real.sin θ : ℂ) := by
    have := pow_sub_pow_conj ρ θ 1
    simpa using this
  have hab0 : a - b ≠ 0 := by
    rw [hab]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      (by exact_mod_cast hρ)) hsC
  have hprod : a * b = (ρ : ℂ) ^ 2 := by
    rw [ha_def, hb_def]
    have : Complex.exp (θ * I) * Complex.exp (-(θ * I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination (ρ : ℂ) ^ 2 * this
  -- 用 a^m - b^m 表示
  have hpm : ∀ m : ℕ, a ^ m - b ^ m = 2 * I * (ρ : ℂ) ^ m * (Real.sin (m * θ) : ℂ) :=
    fun m => pow_sub_pow_conj ρ θ m
  -- 部分分式：z/((z-a)(z-b)) = z/(a-b) (1/(z-a) - 1/(z-b))
  have hpf : z / ((z - a) * (z - b)) = z / (a - b) * (1 / (z - a) - 1 / (z - b)) := by
    field_simp; ring
  rw [hpf, inv_sub_geom hz ha M, inv_sub_geom hz hb M]
  -- 逐项
  have hterm : ∀ m ∈ range M, z / (a - b) * (a ^ (m + 1) / z ^ (m + 1 + 1) - b ^ (m + 1) / z ^ (m + 1 + 1))
      = (ρ : ℂ) ^ m * (Real.sin ((m + 1 : ℕ) * θ) : ℂ) / ((Real.sin θ : ℂ) * z ^ (m + 1)) := by
    intro m _
    have h1 : a ^ (m + 1) / z ^ (m + 1 + 1) - b ^ (m + 1) / z ^ (m + 1 + 1)
        = (a ^ (m + 1) - b ^ (m + 1)) / z ^ (m + 1 + 1) := by ring
    rw [h1, hpm (m + 1), hab]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
    field_simp
    ring
  have hsum : (∑ j ∈ range (M + 1), a ^ j / z ^ (j + 1)) - ∑ j ∈ range (M + 1), b ^ j / z ^ (j + 1)
      = ∑ m ∈ range M, (a ^ (m + 1) / z ^ (m + 1 + 1) - b ^ (m + 1) / z ^ (m + 1 + 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  have hrem : z / (a - b) * (a ^ (M + 1) / (z ^ (M + 1) * (z - a)) - b ^ (M + 1) / (z ^ (M + 1) * (z - b)))
      = (ρ : ℂ) ^ M * (z * (Real.sin ((M + 1 : ℕ) * θ) : ℂ) - ρ * (Real.sin (M * θ) : ℂ))
          / ((Real.sin θ : ℂ) * z ^ M * ((z - a) * (z - b))) := by
    have hnum : a ^ (M + 1) * (z - b) - b ^ (M + 1) * (z - a)
        = z * (a ^ (M + 1) - b ^ (M + 1)) - a * b * (a ^ M - b ^ M) := by ring
    have e1 : z / (a - b) * (a ^ (M + 1) / (z ^ (M + 1) * (z - a)) - b ^ (M + 1) / (z ^ (M + 1) * (z - b)))
        = z * (a ^ (M + 1) * (z - b) - b ^ (M + 1) * (z - a)) / ((a - b) * z ^ (M + 1) * ((z - a) * (z - b))) := by
      field_simp
    rw [e1, hnum, hpm (M + 1), hpm M, hprod, hab]
    field_simp
    ring
  have hsplit : z / (a - b) * ((∑ j ∈ range (M + 1), a ^ j / z ^ (j + 1) + a ^ (M + 1) / (z ^ (M + 1) * (z - a)))
      - (∑ j ∈ range (M + 1), b ^ j / z ^ (j + 1) + b ^ (M + 1) / (z ^ (M + 1) * (z - b))))
      = z / (a - b) * ((∑ j ∈ range (M + 1), a ^ j / z ^ (j + 1)) - ∑ j ∈ range (M + 1), b ^ j / z ^ (j + 1))
        + z / (a - b) * (a ^ (M + 1) / (z ^ (M + 1) * (z - a)) - b ^ (M + 1) / (z ^ (M + 1) * (z - b))) := by
    ring
  rw [hsplit, hsum, hrem, Finset.mul_sum, Finset.sum_congr rfl hterm]


/-- 反射公式（论文 §2.2 使用的形式，含约定 1/Γ(-n) = 0）：s > 0 ⇒ `Γ(s) sin(πs)/π = 1/Γ(1-s)`。 -/
theorem Gamma_sin_div_pi {s : ℝ} (hs : 0 < s) :
    Real.Gamma s * Real.sin (Real.pi * s) / Real.pi = (Real.Gamma (1 - s))⁻¹ := by
  have hπ := Real.pi_pos
  by_cases hsin : Real.sin (Real.pi * s) = 0
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hns : (n : ℝ) = s := by
      have := hn; field_simp at this; linarith [mul_comm (n : ℝ) Real.pi]
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := by rw [hns]; exact hs
      exact_mod_cast (Int.cast_pos.mp this : (0 : ℤ) < n)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have h1s : 1 - s = -(k : ℝ) := by rw [← hns, hk]; push_cast; ring
    rw [hsin, mul_zero, zero_div, h1s, Real.Gamma_neg_nat_eq_zero, inv_zero]
  · have h := Real.Gamma_mul_Gamma_one_sub s
    have hG1 : Real.Gamma (1 - s) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at h
      exact (div_ne_zero hπ.ne' hsin) h.symm
    have hsinπ : Real.sin (Real.pi * s) ≠ 0 := hsin
    have key : Real.Gamma s * Real.sin (Real.pi * s) / Real.pi * Real.Gamma (1 - s) = 1 := by
      rw [div_mul_eq_mul_div, mul_right_comm, h]; field_simp
    exact eq_inv_of_mul_eq_one_left key


/-- (eq:R1)：M = 1 时余项被积函数化为 `(s/π) r^{α-1} N/(zD)`，`N = r^{2α} - 2z r^α cos πα`。
  逐点形式：`-z⁻¹ ρ (z sin 2θ - ρ sin θ) = sin θ · (ρ² - 2zρ cos θ)/z`。 -/
theorem R1_integrand {z : ℂ} (hz : z ≠ 0) (ρ θ : ℝ) :
    -(z⁻¹ * (ρ : ℂ) * (z * (Real.sin (2 * θ) : ℂ) - ρ * (Real.sin θ : ℂ)))
      = (Real.sin θ : ℂ) * (((ρ : ℂ) ^ 2 - 2 * z * ρ * (Real.cos θ : ℂ)) / z) := by
  rw [Real.sin_two_mul]
  push_cast
  field_simp
  ring

end PaperVerify.MLZeros
