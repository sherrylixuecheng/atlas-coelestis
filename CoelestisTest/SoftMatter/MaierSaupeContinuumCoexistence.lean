import Coelestis.SoftMatter.MaierSaupeContinuumCoexistence

/-!
# PS-14 · Tests for the continuum Maier–Saupe coexistence

Non-vacuity: the cubic bound is applied at the admissible field `x = 1/2` (`|x| ≤ 1`), the
derivative theorem fixes the slope `1/105` of the log quotient at zero, and the
hypothesis-free coexistence theorem yields a coexistence coupling above the spinodal value
`1/10`. Known answers: the isotropic partition integral `Z(0) = 1` and the removable value
`1/10` of the log quotient at zero.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Known answer: isotropic normalization `Z(0) = 1`. -/
example : maierSaupeAngularZ 0 = 1 := by
  norm_num [maierSaupeAngularZ, intervalIntegral.integral_const, smul_eq_mul]

/-- Known answer: the log quotient takes its removable value `1/10` at zero. -/
example : maierSaupeLogQuotient 0 = 1 / 10 := by
  simp [maierSaupeLogQuotient]

/-- Through the derivative theorem: the small-field slope is `1/105`. -/
example : deriv maierSaupeLogQuotient 0 = 1 / 105 :=
  maierSaupe_logQuotient_derivative.deriv

/-- Through the cubic bound at the admissible field `x = 1/2`. -/
example : |maierSaupeAngularZ (1 / 2) - (1 + (1 / 2) ^ 2 / 10 + (1 / 2) ^ 3 / 105)| ≤
    |(1 / 2 : ℝ)| ^ 4 :=
  maierSaupe_angular_cubic_bound (1 / 2) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num)

/-- Through the coexistence theorem: the coexistence coupling exceeds the spinodal `1/10`
and the ordered branch has a positive field. -/
example : ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
    b * y ^ 2 - Real.log (maierSaupeAngularZ y) = 0 := by
  obtain ⟨b, y, hb, hy, -, hFy, -⟩ := maierSaupe_continuum_prolate_coexistence
  exact ⟨b, y, hb, hy, hFy⟩

end Coelestis.SoftMatter
