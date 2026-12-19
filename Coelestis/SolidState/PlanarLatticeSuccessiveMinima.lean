import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Successive minima of a Gauss-reduced planar basis (SS-16)

For a rank-two basis b₁, b₂, take dᵢ = ‖bᵢ‖² and c = ⟪b₁, b₂⟫.
The reduced Gram conditions d₁ ≤ d₂ and 2|c| ≤ d₁ bound the mixed term
in every integer linear combination. A lattice vector independent of b₁ has
a nonzero second coefficient and length at least ‖b₂‖. Every nonzero integer multiple of b₁
has length at least ‖b₁‖. The theorems use the scalar Gram coefficients.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

/-- Every combination with nonzero second coefficient has squared length at least d₂. -/
theorem gauss_reduced_second_length (d₁ d₂ c : ℝ) (h : 0 ≤ d₁) (hOrder : d₁ ≤ d₂)
    (hRed : 2 * |c| ≤ d₁) (m n : ℤ) (hn : n ≠ 0) :
    d₂ ≤ (m : ℝ) ^ 2 * d₁ + 2 * ((m : ℝ) * n) * c + (n : ℝ) ^ 2 * d₂ := by
  have hnI : (1 : ℤ) ≤ n ^ 2 := by
    have := sq_pos_of_ne_zero hn
    omega
  have hInteger : (1 : ℤ) ≤ m ^ 2 + n ^ 2 - |m * n| := by
    by_contra! hLt
    have hLe : m ^ 2 + n ^ 2 - |m * n| ≤ 0 := by omega
    by_cases hmn : 0 ≤ m * n
    · rw [abs_of_nonneg hmn] at hLe
      nlinarith [sq_nonneg (m - n)]
    · rw [abs_of_neg (lt_of_not_ge hmn)] at hLe
      nlinarith [sq_nonneg (m + n)]
  have hnR : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnI
  have hR : (1 : ℝ) ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 - |(m : ℝ) * n| := by
    exact_mod_cast hInteger
  have hCross : -(d₁ * |(m : ℝ) * n|) ≤ 2 * ((m : ℝ) * n) * c := by
    calc
      _ ≤ -|2 * c * ((m : ℝ) * n)| := by
        rw [abs_mul (2 * c) ((m : ℝ) * n), abs_mul 2 c, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        exact neg_le_neg (mul_le_mul_of_nonneg_right hRed (abs_nonneg _))
      _ ≤ _ := by simpa only [mul_assoc, mul_comm c] using
        (neg_abs_le (2 * c * ((m : ℝ) * n)))
  nlinarith [mul_nonneg (sub_nonneg.mpr hOrder) (sub_nonneg.mpr hnR),
    mul_nonneg h (sub_nonneg.mpr hR)]

/-- The first reduced basis vector is shortest among nonzero integer combinations. -/
theorem gauss_reduced_first_length (d₁ d₂ c : ℝ) (h : 0 ≤ d₁) (hOrder : d₁ ≤ d₂)
    (hRed : 2 * |c| ≤ d₁) (m n : ℤ) (hPair : m ≠ 0 ∨ n ≠ 0) :
    d₁ ≤ (m : ℝ) ^ 2 * d₁ + 2 * ((m : ℝ) * n) * c + (n : ℝ) ^ 2 * d₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hm := hPair.resolve_right (not_not.mpr rfl)
    have hmI : (1 : ℤ) ≤ m ^ 2 := by
      have := sq_pos_of_ne_zero hm
      omega
    have hmR : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hmI
    simpa using mul_le_mul_of_nonneg_right hmR h
  · exact hOrder.trans (gauss_reduced_second_length d₁ d₂ c h hOrder hRed m n hn)

end Coelestis.SolidState
