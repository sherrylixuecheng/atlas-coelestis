import Coelestis.RateTheory.InvertedParabolaWave

/-!
# RT-12 (owed step) · Tests for the inverted-parabola wave function

Known answers: the rotation satisfies `κ² = -i`, the Laplace exponent at zero energy is `-1/2`,
and at `y = 0` the modulus identity gives `|Γ(1/2)|² = π`, which agrees with Mathlib's
`Γ(1/2) = √π`. Witness: with `m = ħ = ω = 1` and `E = 0` (barrier-top energy) the wave function
solves the Schrödinger equation and is nonzero at `x = 0`; so is the solution at `E = -2`
(below the barrier top). Transmission: at the barrier top (`E = 0`) the derived transmission is
exactly `1/2`; the scattering problem has a solution at `ε = 0`; and at `β ħ ω_b = π` (half the
crossover value) the thermal correction is Bell's factor at `x = π/2`, which equals `π/2`.
-/

namespace Coelestis.RateTheory.Test

open Complex

example : ihoRotation ^ 2 = -I := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [ihoRotation, mul_pow, h2]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

example : ihoExponent 0 = -(1 / 2 : ℂ) := by simp [ihoExponent]

/-- The modulus identity at `y = 0` reproduces `|Γ(1/2)|² = (√π)² = π`. -/
example : ‖Complex.Gamma (1 / 2)‖ ^ 2 = Real.pi := by
  have h := norm_Gamma_half_add_mul_I_sq 0
  simpa using h

example : ‖Complex.Gamma (1 / 2)‖ ^ 2 = Real.pi := by
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  rw [Complex.Gamma_one_half_eq, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hre,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt Real.pi_pos.le]

/-- Non-vacuity witness at the barrier-top energy. -/
example : (∃ ψ' ψ'' : ℝ → ℂ, ∀ x : ℝ,
      HasDerivAt (invertedParabolaWave 1 1 1 0) (ψ' x) x ∧ HasDerivAt ψ' (ψ'' x) x ∧
      -((1 ^ 2 / (2 * 1) : ℝ) : ℂ) * ψ'' x -
          ((1 * 1 ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) * invertedParabolaWave 1 1 1 0 x =
        ((0 : ℝ) : ℂ) * invertedParabolaWave 1 1 1 0 x) ∧
    invertedParabolaWave 1 1 1 0 0 ≠ 0 :=
  ⟨invertedParabolaWave_schrodinger one_pos one_pos one_pos,
    invertedParabolaWave_zero_ne_zero 1 1 1 0⟩

/-- A below-barrier energy is also covered, with a nonzero solution. -/
example : ihoWave (-2) 0 ≠ 0 ∧ HasDerivAt (ihoWaveDeriv (-2))
    (-(((0 : ℝ) : ℂ) ^ 2 / 4 + ((-2 : ℝ) : ℂ)) * ihoWave (-2) 0) 0 :=
  ⟨ihoWave_zero_ne_zero _, ihoWaveDeriv_hasDerivAt _ _⟩

/-- Known answer: at the barrier top half of the incident flux is transmitted. -/
example : ihoTransmission 0 = 1 / 2 := by
  rw [ihoTransmission_eq]; norm_num

/-- Known answer in physical units: `E = 0` gives `T = 1/2` for any `ħ, ω`. -/
example : invertedParabolaTransmission 1 1 0 = 1 / 2 := by
  rw [invertedParabolaTransmission_eq]; norm_num

/-- Non-vacuity witness: the scattering problem has a solution at the barrier top. -/
example : ∃ ψ : ℝ → ℂ, ∃ τ ρ : ℂ, IsIHOScattering 0 ψ τ ρ :=
  (isIHOScattering_existsUnique 0).1

/-- Known answer: at `β ħ ω_b = π` the correction is `(π/2)/sin(π/2) = π/2`. -/
example : thermalTunnellingCorrection 1 (invertedParabolaTransmission 1 Real.pi) =
    Real.pi / 2 := by
  rw [thermalTunnellingCorrection_invertedParabola one_pos one_pos Real.pi_pos (by nlinarith [Real.pi_pos])]
  simp [bellParabolicFactor]

end Coelestis.RateTheory.Test
