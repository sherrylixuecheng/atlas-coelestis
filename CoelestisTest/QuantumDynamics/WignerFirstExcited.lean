import Coelestis.QuantumDynamics.WignerFirstExcited

/-!
# Tests for the first-excited-state Wigner function (QD-13)

* Known answers: the normalised `W₁(0,0) = -1/π`; `W₁` vanishes on the circle `x² + p² = 1/2`.
* Non-vacuity: the normalised state `√2 π^{-1/4} x e^{-x²/2}` exists in `𝓢(ℝ, ℂ)`, so the
  hypothesis of `wigner_first_excited_normalized` can be met.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerFirstExcited

open SchwartzMap Polynomial Coelestis.QuantumDynamics

/-- Non-vacuity: the normalised first excited state is a Schwartz function. -/
theorem exists_normalized_excited : ∃ ψ : 𝓢(ℝ, ℂ), ∀ x : ℝ, ψ x =
    ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ) := by
  obtain ⟨ψ, hψ⟩ := exists_schwartz_poly_gaussian
    (C ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * X) (1 / 2) 0 (by norm_num)
  refine ⟨ψ, fun x => ?_⟩
  rw [hψ, eval_mul, eval_C, eval_X]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [show -(1 / 2 : ℂ) * (x : ℂ) ^ 2 + 0 * x = -(x : ℂ) ^ 2 / 2 by ring]
  ring

/-- Known answer: `W₁(0,0) = -1/π`. -/
example (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x : ℝ, ψ x =
    ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ)) :
    wigner 1 ψ 0 0 = ((-1 / Real.pi : ℝ) : ℂ) := by
  rw [wigner_first_excited_normalized ψ hψ]
  norm_num

/-- Known answer: `W₁` vanishes on the circle `x² + p² = 1/2`. -/
example (ψ : 𝓢(ℝ, ℂ)) (hψ : ∀ x : ℝ, ψ x =
    ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ)) :
    wigner 1 ψ (1 / 2) (1 / 2) = 0 := by
  rw [wigner_first_excited_normalized ψ hψ]
  norm_num

/-- Non-vacuity: the hypothesis is met, and the value at the origin is negative. -/
example : ∃ ψ : 𝓢(ℝ, ℂ), (wigner 1 ψ 0 0).re < 0 := by
  obtain ⟨ψ, hψ⟩ := exists_normalized_excited
  refine ⟨ψ, ?_⟩
  rw [wigner_first_excited_normalized ψ hψ]
  norm_num
  exact div_neg_of_neg_of_pos (by norm_num) Real.pi_pos

end CoelestisTest.QuantumDynamics.WignerFirstExcited
