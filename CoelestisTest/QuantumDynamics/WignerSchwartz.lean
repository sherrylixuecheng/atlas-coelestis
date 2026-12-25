import Coelestis.QuantumDynamics.WignerSchwartz

/-!
# Tests for the Wigner functions of Schwartz states (QD-13)

* Known answers: the Wigner function is quadratic in the state, `W_{cψ} = |c|² W_ψ`, and the
  momentum operator acts as `-iħ d/dx`.
* Non-vacuity: the hypotheses `0 < ħ` of the marginal and expectation theorems hold for `ħ = 1`,
  and the energy expectation `⟨ψ, (p̂²/2 + x̂²/2) ψ⟩` of the harmonic oscillator is read off the
  Wigner function for any Schwartz state.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerSchwartz

open MeasureTheory SchwartzMap ComplexConjugate Coelestis.QuantumDynamics

/-- Known answer: `W_{cψ}(x,p) = |c|² W_ψ(x,p)`. -/
example (ħ : ℝ) (c : ℂ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (c • ψ) x p = ((‖c‖ ^ 2 : ℝ) : ℂ) * wigner ħ ψ x p := by
  have hCorr : ∀ y, wignerCorr (c • ψ) x y = ((‖c‖ ^ 2 : ℝ) : ℂ) * wignerCorr ψ x y := by
    intro y
    simp only [wignerCorr, smul_apply, smul_eq_mul, map_mul]
    push_cast
    rw [← Complex.mul_conj']
    ring
  simp only [wigner, hCorr, mul_assoc, integral_const_mul]
  ring

/-- Known answer: the momentum operator is `-iħ d/dx`. -/
example (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momOpS ħ ψ x = -(Complex.I * ħ) * deriv (ψ : ℝ → ℂ) x :=
  momOpS_apply ħ ψ x

/-- Non-vacuity: with `ħ = 1`, the harmonic-oscillator energy `⟨ψ, (p̂²/2 + x̂²/2) ψ⟩` equals the
phase-space average of `p²/2 + x²/2` against the Wigner function (in iterated form). -/
example (ψ : 𝓢(ℝ, ℂ)) :
    (1 / 2 : ℂ) * (∫ p : ℝ, (p : ℂ) ^ 2 * ∫ x, wigner 1 ψ x p) +
        (∫ x : ℝ, ∫ p, (Polynomial.C (1 / 2 : ℂ) * Polynomial.X ^ 2).eval (x : ℂ) * wigner 1 ψ x p) =
      (1 / 2 : ℂ) * (∫ x, conj (ψ x) * (momOpS 1 ^ 2) ψ x) +
        ∫ x, conj (ψ x) * ((1 / 2 : ℂ) * (x : ℂ) ^ 2 * ψ x) := by
  rw [integral_momentum_pow_mul_wigner 1 one_pos ψ 2,
    integral_polynomial_position_mul_wigner 1 one_pos ψ]
  simp

end CoelestisTest.QuantumDynamics.WignerSchwartz
