import Coelestis.QuantumDynamics.WeylMoyalPolynomial

/-!
# Tests for the Weyl correspondence and Moyal evolution (QD-13)

Known answers: `x ⋆ p = xp + iħ/2`, `p ⋆ x = xp - iħ/2`, the Weyl ordering of `xp` is
`(x̂p̂ + p̂x̂)/2`, `{x, p}_M = 1` and `{x³, p³}_M = 9x²p² - (3/2)ħ²`. Non-vacuity: the free particle `H = p²/2` with the
Heisenberg-picture symbol `ρ(t) = x - t p` satisfies every hypothesis of `moyal_evolution`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics.WeylMoyalPolynomialTest

open MvPolynomial Coelestis.QuantumDynamics

/-- Known answer: `x ⋆ p = x p + iħ/2`. -/
example (ħ : ℝ) : moyalStar ħ (X 0) (X 1) = X 0 * X 1 + C (Complex.I * ħ / 2) := by
  rw [moyalStar_X0_left, pderiv_X_self, smul_eq_C_mul, mul_one]

/-- Known answer: `p ⋆ x = x p - iħ/2`. -/
example (ħ : ℝ) : moyalStar ħ (X 1) (X 0) = X 0 * X 1 - C (Complex.I * ħ / 2) := by
  rw [moyalStar_X1_left, pderiv_X_self, smul_eq_C_mul, mul_one, mul_comm]

/-- Known answer: the Weyl ordering of `x p` is `(x̂ p̂ + p̂ x̂) / 2`. -/
example (ħ : ℝ) : weylMonoOp ħ 1 1 = (2 : ℂ)⁻¹ • (momOp ħ * posOp + posOp * momOp ħ) := by
  simp [weylMonoOp, weylSum, Finset.sum_range_succ]

/-- Known answer: `{x, p}_M = 1`. -/
example (ħ : ℝ) (hħ : ħ ≠ 0) : moyalBracket ħ (X 0) (X 1) = 1 := by
  rw [moyalBracket_eq_poisson_of_left_degree_le_two ħ hħ _ _ (by rw [totalDegree_X]; norm_num)]
  simp [poissonBracket]

/-- Known answer with a genuine `ħ²` correction: `{x³, p³}_M = 9x²p² - (3/2)ħ²`. -/
example (ħ : ℝ) (hħ : ħ ≠ 0) :
    moyalBracket ħ (X 0 ^ 3) (X 1 ^ 3) = 9 * X 0 ^ 2 * X 1 ^ 2 - C (3 / 2 * (ħ : ℂ) ^ 2) := by
  have hT : moyalTerm 3 (X 0 ^ 3 : PhaseSym) (X 1 ^ 3) = 36 := by
    simp [moyalTerm, iterPDeriv, symDX, symDP, Finset.sum_range_succ, pow_succ]
    norm_num
  rw [moyalBracket_eq_poisson_add ħ hħ, moyalRemainder, totalDegree_X_pow, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [show (0 : ℕ) + 3 = 3 from rfl, hT,
    moyalTerm_eq_zero_of_totalDegree_lt (1 + 3) _ _ (by rw [totalDegree_X_pow]; norm_num),
    moyalTerm_eq_zero_of_totalDegree_lt (2 + 3) _ _ (by rw [totalDegree_X_pow]; norm_num),
    moyalTerm_eq_zero_of_totalDegree_lt (3 + 3) _ _ (by rw [totalDegree_X_pow]; norm_num)]
  simp [poissonBracket, Nat.factorial, smul_eq_C_mul]
  rw [show (C ((-1 + -1) / (8 * 6) : ℂ) : PhaseSym) * 36 = -C (3 / 2) by
    rw [show (36 : PhaseSym) = C 36 from (map_ofNat C 36).symm, ← map_mul, ← map_neg]; norm_num]
  ring

/-- Non-vacuity of `moyal_evolution`: the free particle `H = p²/2` and `ρ(t) = x - t p`, whose
time derivative is `-p`, satisfy the coefficient-derivative and von Neumann hypotheses. -/
example (ħ : ℝ) (hħ : ħ ≠ 0) (t : ℝ) (s : Fin 2 →₀ ℕ) :
    HasDerivAt (fun τ : ℝ => (X 0 - (τ : ℂ) • X 1 : PhaseSym).coeff s)
      ((moyalBracket ħ ((1 / 2 : ℂ) • X 1 ^ 2) (X 0 - (t : ℂ) • X 1)).coeff s) t := by
  have hDeriv : ∀ (t : ℝ) (s : Fin 2 →₀ ℕ),
      HasDerivAt (fun τ : ℝ => (X 0 - (τ : ℂ) • X 1 : PhaseSym).coeff s) ((-X 1 : PhaseSym).coeff s) t := by
    intro t s
    have hId : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have hLin := (hId.mul_const ((X 1 : PhaseSym).coeff s)).const_sub ((X 0 : PhaseSym).coeff s)
    simpa using hLin
  have hH : weylQuant ħ ((1 / 2 : ℂ) • X 1 ^ 2) = (1 / 2 : ℂ) • (momOp ħ * momOp ħ) := by
    have hPow := weylQuant_linear_pow ħ 0 1 2
    simp only [map_zero, zero_mul, map_one, one_mul, zero_add, zero_smul, one_smul] at hPow
    rw [map_smul, hPow, pow_two]
  have hVN : ∀ t : ℝ, (Complex.I * ħ) • weylQuant ħ (-X 1) =
      weylQuant ħ ((1 / 2 : ℂ) • X 1 ^ 2) * weylQuant ħ (X 0 - (t : ℂ) • X 1) -
        weylQuant ħ (X 0 - (t : ℂ) • X 1) * weylQuant ħ ((1 / 2 : ℂ) • X 1 ^ 2) := by
    intro t
    have hpx : momOp ħ * posOp = posOp * momOp ħ - (Complex.I * ħ) • (1 : PolyOp) := by
      rw [← posOp_momOp_commutator]; abel
    have hppx : momOp ħ * (momOp ħ * posOp) =
        posOp * (momOp ħ * momOp ħ) - (2 * (Complex.I * ħ)) • momOp ħ := by
      rw [hpx, mul_sub, ← mul_assoc, hpx, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        mul_assoc]
      module
    rw [hH, map_neg, map_sub, map_smul, weylQuant_X0, weylQuant_X1]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, hppx]
    module
  exact moyal_evolution ħ hħ ((1 / 2 : ℂ) • X 1 ^ 2) (fun τ => X 0 - (τ : ℂ) • X 1)
    (fun _ => -X 1) hDeriv hVN t s

end Coelestis.QuantumDynamics.WeylMoyalPolynomialTest
