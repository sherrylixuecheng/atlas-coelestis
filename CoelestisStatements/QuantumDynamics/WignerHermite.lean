import CoelestisStatements.QuantumDynamics.WignerGaussian
import CoelestisStatements.QuantumDynamics.WignerGaussianPath

/-!
# Hermite functions: oscillator eigenstates, orthonormality and `W_n(0,0) = (-1)ⁿ/π` (QD-13)

Theory. The harmonic oscillator `Ĥ = (p̂² + x̂²)/2` (`ħ = m = ω = 1`) has the Hermite functions
`ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}` as eigenfunctions, `Ĥψ_n = (n + 1/2) ψ_n`, where
`Heₙ` is the probabilists' Hermite polynomial (Mathlib's `Polynomial.hermite`). They are
orthonormal in `L²(ℝ)`, and since `ψ_n` has parity `(-1)ⁿ`, the Wigner function at the
phase-space origin is `W_n(0,0) = (-1)ⁿ/π` (Royer's parity formula).

Version (one degree of freedom, `ħ = 1`). `hermiteC n` is `Heₙ` with complex coefficients and
`hermiteFun n` the normalised Hermite function above; states in `𝓢(ℝ, ℂ)`;
`Ĥ = schrodingerHam 1 1 (x²/2)`; the inner product is `∫ conj φ · ψ`.

Results.
* `derivative_hermite_succ` (ladder identity): `Heₙ₊₁' = (n + 1) Heₙ`.
* `hermite_ode`: `Heₙ'' - X Heₙ' + n Heₙ = 0`.
* `hermite_comp_neg`: `Heₙ(-X) = (-1)ⁿ Heₙ`.
* `exists_schwartz_hermiteFun`: every `ψ_n` is a Schwartz function.
* `schrodingerHam_hermiteFun`: `Ĥψ_n = (n + 1/2) ψ_n`.
* `integral_hermiteFun_mul`: `∫ conj ψ_m ψ_n = δ_{mn}`.
* `wigner_hermiteFun_origin`: `W_n(0,0) = (-1)ⁿ/π`.

Proof sketch. From Mathlib's recurrence `Heₙ₊₁ = X Heₙ - Heₙ'` an induction gives
`Heₙ₊₁' = (n + 1) Heₙ`, hence the Hermite equation and the parity. For `q(x) e^{-x²/2}`,
`Ĥ(q e^{-x²/2}) = (q/2 - q''/2 + x q') e^{-x²/2}`; with `q(x) = Heₙ(√2 x)` the Hermite equation gives
`(n + 1/2) q`. Orthogonality: on `I(q) = ∫ q(u) e^{-u²/2} du` one has `I(q' - Xq) = 0` (the
integral of a derivative of a Schwartz function), so `I(A Heₙ₊₁) = I(A' Heₙ)`, and induction gives
`I(Heₘ Heₙ) = δ_{mn} n! √(2π)`; the substitution `u = √2 x` turns this into orthonormality. At the
origin the Wigner integrand is `(-1)ⁿ |ψ_n(y/2)|²`, whose integral is `2(-1)ⁿ`.

Not covered: the closed form `W_n = (-1)ⁿ π⁻¹ Lₙ(2(x² + p²)) e^{-x²-p²}` for `n ≥ 2` (only `n = 1`,
in `WignerFirstExcited`), completeness of the Hermite functions in `L²`, and Hermite functions of
general mass, frequency and `ħ`.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Polynomial

/-! ### Hermite polynomials -/

/-- **Ladder identity.** `Heₙ₊₁' = (n + 1) Heₙ` for Mathlib's (probabilists') Hermite polynomials. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C ((n : ℤ) + 1) * hermite n := by
  sorry

/-- **The Hermite equation.** `Heₙ'' - X Heₙ' + n Heₙ = 0`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + C (n : ℤ) * hermite n = 0 := by
  sorry

/-- **Parity.** `Heₙ(-X) = (-1)ⁿ Heₙ`. -/
theorem hermite_comp_neg (n : ℕ) : (hermite n).comp (-X) = C ((-1 : ℤ) ^ n) * hermite n := by
  sorry

/-- Mathlib's Hermite polynomial `Heₙ` with complex coefficients. -/
noncomputable def hermiteC (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

/-! ### Hermite functions -/

/-- The normalisation constant `(n! √π)^{-1/2}`. -/
noncomputable def hermiteNorm (n : ℕ) : ℝ := (Real.sqrt (n.factorial * Real.sqrt Real.pi))⁻¹

/-- The normalised Hermite function `ψ_n(x) = (n! √π)^{-1/2} Heₙ(√2 x) e^{-x²/2}`. -/
noncomputable def hermiteFun (n : ℕ) (x : ℝ) : ℂ :=
  (hermiteNorm n : ℂ) * (hermiteC n).eval ((Real.sqrt 2 * x : ℝ) : ℂ) *
    ((Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)

/-- **Hermite functions are Schwartz functions.** -/
theorem exists_schwartz_hermiteFun (n : ℕ) : ∃ φ : 𝓢(ℝ, ℂ), ∀ x, φ x = hermiteFun n x := by
  sorry

/-- **Hermite functions are oscillator eigenstates.** `Ĥψ_n = (n + 1/2) ψ_n` for
`Ĥ = (p̂² + x̂²)/2`. -/
theorem schrodingerHam_hermiteFun (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = ((n : ℂ) + 1 / 2) • φ := by
  sorry

/-! ### Orthonormality -/

/-- **Orthonormality of the Hermite functions.** `∫ conj ψ_m ψ_n = δ_{mn}`. -/
theorem integral_hermiteFun_mul (m n : ℕ) :
    ∫ x : ℝ, conj (hermiteFun m x) * hermiteFun n x = if m = n then 1 else 0 := by
  sorry

/-! ### The Wigner function at the origin -/

/-- **Royer's parity formula for Hermite functions.** `W_n(0,0) = (-1)ⁿ/π`. -/
theorem wigner_hermiteFun_origin (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x, φ x = hermiteFun n x) :
    wigner 1 φ 0 0 = (((-1) ^ n / Real.pi : ℝ) : ℂ) := by
  sorry

end Coelestis.QuantumDynamics
