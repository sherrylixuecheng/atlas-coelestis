import Coelestis.QuantumDynamics.WignerHermite
import Coelestis.QuantumDynamics.WignerFirstExcited

/-!
# Tests for Hermite functions (QD-13)

* Known answers: `He₂' = 2 He₁ = 2X`; `ψ₁(x) = √2 π^{-1/4} x e^{-x²/2}`, so the parity formula
  `W₁(0,0) = -1/π` agrees with the independent closed form of `WignerFirstExcited`;
  `∫ conj ψ₀ ψ₁ = 0` and `∫ |ψ₂|² = 1`.
* Non-vacuity: `ψ₂` is a Schwartz function, an eigenstate with eigenvalue `5/2`, and has
  `W₂(0,0) = 1/π`, so all hypotheses can be met together.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumDynamics.WignerHermite

open SchwartzMap Polynomial Coelestis.QuantumDynamics ComplexConjugate

/-- Known answer: `He₂' = 2X`. -/
example : derivative (hermite 2) = C 2 * X := by
  rw [derivative_hermite_succ, hermite_one]
  norm_num

private lemma hermiteNorm_one : hermiteNorm 1 = Real.pi ^ (-(1 / 4 : ℝ)) := by
  rw [hermiteNorm, Nat.factorial_one, Nat.cast_one, one_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]
  norm_num

/-- Known answer: `ψ₁(x) = √2 π^{-1/4} x e^{-x²/2}`. -/
theorem hermiteFun_one (x : ℝ) : hermiteFun 1 x =
    ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ) := by
  simp only [hermiteFun, hermiteC, hermite_one, Polynomial.map_X, eval_X, hermiteNorm_one]
  push_cast
  ring

/-- Known answer: the parity formula and the closed form of `W₁` agree at the origin. -/
example (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun 1 x) :
    wigner 1 φ 0 0 = ((-1 / Real.pi : ℝ) : ℂ) ∧
      wigner 1 φ 0 0 = (((2 * (0 ^ 2 + 0 ^ 2) - 1) * Real.exp (-(0 ^ 2) - 0 ^ 2) / Real.pi : ℝ) : ℂ) := by
  refine ⟨?_, wigner_first_excited_normalized φ (fun x => by rw [hφ, hermiteFun_one]) 0 0⟩
  rw [wigner_hermiteFun_origin 1 φ hφ]
  norm_num

/-- Known answers: `ψ₀ ⟂ ψ₁` and `‖ψ₂‖ = 1`. -/
example : (∫ x : ℝ, conj (hermiteFun 0 x) * hermiteFun 1 x) = 0 ∧
    (∫ x : ℝ, conj (hermiteFun 2 x) * hermiteFun 2 x) = 1 := by
  refine ⟨?_, ?_⟩ <;> rw [integral_hermiteFun_mul] <;> norm_num

/-- Non-vacuity: `ψ₂` exists in `𝓢(ℝ, ℂ)`, has eigenvalue `5/2` and `W₂(0,0) = 1/π`. -/
example : ∃ φ : 𝓢(ℝ, ℂ), (∀ x, φ x = hermiteFun 2 x) ∧
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (5 / 2 : ℂ) • φ ∧
    wigner 1 φ 0 0 = ((1 / Real.pi : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_hermiteFun 2
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [schrodingerHam_hermiteFun 2 φ hφ]
    norm_num
  · rw [wigner_hermiteFun_origin 2 φ hφ]
    norm_num

end CoelestisTest.QuantumDynamics.WignerHermite
