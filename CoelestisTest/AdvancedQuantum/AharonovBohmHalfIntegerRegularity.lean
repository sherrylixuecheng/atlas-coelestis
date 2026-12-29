import Coelestis.AdvancedQuantum.AharonovBohmHalfIntegerRegularity

/-! Known answers and a non-vacuity witness for the regularity of the half-integer profile. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Known answer at order `1/2`: `S_0 = sin`, so the bound is `|sin x| ≤ x`. -/
example (x : ℝ) (hx : 0 < x) : |Real.sin x| ≤ x := by
  have h := abs_abRiccatiBessel_le 0 hx
  have h0 : abRiccatiBessel 0 x = Real.sin x := by
    simp [abRiccatiBessel, abRiccatiForm, abRiccatiCoeffs]
  rwa [h0, zero_add, pow_one] at h

/-- Known answer at order `3/2`: `S_1(x) = sin x / x − cos x = O(x²)` at the origin. -/
example (x : ℝ) (hx : 0 < x) : |Real.sin x / x - Real.cos x| ≤ x ^ 2 := by
  have h := abs_abRiccatiBessel_le 1 hx
  have h1 : abRiccatiBessel 1 x = Real.sin x / x - Real.cos x := by
    simp only [abRiccatiBessel, abRiccatiForm]
    rw [show x - ((1 : ℕ) : ℝ) * Real.pi / 2 = x - Real.pi / 2 by push_cast; ring,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    simp [abRiccatiCoeffs]
    ring
  rwa [h1] at h

/-- Witness at order `5/2` (`n = 2`, `k = 1`): a nonzero regular radial solution exists, and the
uniqueness hypotheses are met by it. -/
example : ∃ f : ℝ → ℝ, (∀ r, 0 < r → DifferentiableAt ℝ f r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) ∧
    (∀ r, 0 < r → abRadialKinetic (((2 : ℕ) : ℝ) + 1 / 2) f r = (1 : ℝ) ^ 2 * r ^ 2 * f r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) ∧ (∃ r, 0 < r ∧ f r ≠ 0) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, _⟩ := ab_half_integer_regular_exists_unique 2 1 one_pos
  exact ⟨_, h1, h2, h3, h4, h5⟩

end Coelestis.AdvancedQuantum
