import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# A Lagrange-reduced planar basis realizes both successive minima (SS-08)

Setting: `E` a real inner-product space and `b₁ b₂ : E` with `‖b₁‖ ≤ ‖b₂‖` and
`2 |⟪b₁, b₂⟫| ≤ ‖b₁‖²` (Lagrange-Gauss reduced). Lattice vectors are integer combinations
`m b₁ + n b₂` with `m n : ℤ`; no lattice API is used.

Proved, in vector form: every combination with `(m, n) ≠ (0, 0)` has norm at least `‖b₁‖`, and
every combination with `n ≠ 0` has norm at least `‖b₂‖`. Both bounds are attained (by `b₁` and
`b₂`), so `‖b₁‖` is the least norm of a nonzero combination and `‖b₂‖` is the least norm of a
combination with nonzero `b₂`-coefficient. When `b₁, b₂` are linearly independent the
combinations with `n ≠ 0` are exactly the lattice vectors independent of `b₁`, so these are the
first and second successive minima; the inequalities themselves do not need independence, so
it is not assumed.

Proof sketch: `‖m b₁ + n b₂‖² = m² ‖b₁‖² + 2 m n ⟪b₁, b₂⟫ + n² ‖b₂‖²`; the reduction bound
`2 m n ⟪b₁, b₂⟫ ≥ -|m n| ‖b₁‖²` and the integer inequality `m² + n² - |m n| ≥ 1` for `n ≠ 0`
give the second bound; the first follows from it or from `m² ≥ 1`.

Not covered: the existence of a reduced basis (imported SS-08.1), the reduction algorithm and
its termination, uniqueness of the reduced basis, higher rank (Minkowski, LLL). The scalar Gram
form of the same inequalities is SS-16.
Catalogue id: SS-08 (parent; vector form of SS-16). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma reduced_gram_second (d₁ d₂ c : ℝ) (h : 0 ≤ d₁) (hOrder : d₁ ≤ d₂)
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

private lemma norm_combination_sq (b₁ b₂ : E) (m n : ℝ) :
    ‖m • b₁ + n • b₂‖ ^ 2 = m ^ 2 * ‖b₁‖ ^ 2 + 2 * (m * n) * ⟪b₁, b₂⟫ + n ^ 2 * ‖b₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Second minimum: a reduced basis bounds below by `‖b₂‖` every integer combination whose
`b₂`-coefficient is nonzero. -/
theorem reduced_basis_second_minimum (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) (m n : ℤ) (hn : n ≠ 0) :
    ‖b₂‖ ≤ ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖ := by
  have hSq : ‖b₁‖ ^ 2 ≤ ‖b₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hOrder 2
  have h := reduced_gram_second (‖b₁‖ ^ 2) (‖b₂‖ ^ 2) ⟪b₁, b₂⟫ (sq_nonneg _) hSq hRed m n hn
  rw [← norm_combination_sq b₁ b₂ (m : ℝ) (n : ℝ)] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- First minimum: a reduced basis bounds below by `‖b₁‖` every nonzero integer combination. -/
theorem reduced_basis_first_minimum (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) (m n : ℤ) (hPair : m ≠ 0 ∨ n ≠ 0) :
    ‖b₁‖ ≤ ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hm := hPair.resolve_right (not_not.mpr rfl)
    have hmR : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hm
    rw [Int.cast_zero, zero_smul, add_zero, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hmR (norm_nonneg b₁)]
  · exact hOrder.trans (reduced_basis_second_minimum b₁ b₂ hOrder hRed m n hn)

/-- `‖b₁‖` is the least norm of a nonzero integer combination and `‖b₂‖` the least norm of a
combination with nonzero `b₂`-coefficient. -/
theorem reduced_basis_successive_minima (b₁ b₂ : E) (hOrder : ‖b₁‖ ≤ ‖b₂‖)
    (hRed : 2 * |⟪b₁, b₂⟫| ≤ ‖b₁‖ ^ 2) :
    IsLeast {r : ℝ | ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ r = ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖} ‖b₁‖ ∧
      IsLeast {r : ℝ | ∃ m n : ℤ, n ≠ 0 ∧ r = ‖(m : ℝ) • b₁ + (n : ℝ) • b₂‖} ‖b₂‖ := by
  refine ⟨⟨⟨1, 0, Or.inl one_ne_zero, by simp⟩, ?_⟩, ⟨⟨0, 1, one_ne_zero, by simp⟩, ?_⟩⟩
  · intro r hr
    obtain ⟨m, n, hPair, rfl⟩ := hr
    exact reduced_basis_first_minimum b₁ b₂ hOrder hRed m n hPair
  · intro r hr
    obtain ⟨m, n, hn, rfl⟩ := hr
    exact reduced_basis_second_minimum b₁ b₂ hOrder hRed m n hn

end Coelestis.SolidState
