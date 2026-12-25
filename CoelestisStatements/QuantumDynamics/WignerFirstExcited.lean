import CoelestisStatements.QuantumDynamics.WignerGaussian
import CoelestisStatements.QuantumDynamics.WignerGaussianPath

/-!
# The Wigner function of the first excited oscillator state in closed form (QD-13)

Theory. The Wigner function of the `n`-th harmonic-oscillator eigenstate is
`W_n(x,p) = (-1)ⁿ π⁻¹ Lₙ(2(x² + p²)) e^{-x²-p²}` (`ħ = m = ω = 1`, `Lₙ` the Laguerre polynomial).
For `n = 1`, `L₁(u) = 1 - u`, so `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`. This module derives
that closed form from the definition of the Wigner function.

Version (one degree of freedom, `ħ = 1`). The state is `φ(x) = x e^{-x²/2}` in `𝓢(ℝ, ℂ)`, or its
normalised multiple `√2 π^{-1/4} x e^{-x²/2}`; `wigner` is the integral
`(2π)⁻¹ ∫ conj φ(x + y/2) φ(x - y/2) e^{ipy} dy`.

Results.
* `wigner_first_excited`: `W_φ(x,p) = (x² + p² - 1/2) e^{-x²-p²}/√π`.
* `wigner_first_excited_normalized`: for the normalised state,
  `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`, the `n = 1` Laguerre formula.

Proof sketch. The correlation is `(x² - y²/4) e^{-x²} e^{-y²/4}`. With `E(y) = e^{-y²/4 + ipy}`,
`∫ E = 2√π e^{-p²}` (Mathlib's Gaussian Fourier integral), and
`y² E = F' + (2 - 4p²) E` with `F(y) = (-2y - 4ip) E(y)`; `F` and `F'` are polynomial times
Gaussian, hence Schwartz and integrable, so `∫ F' = 0`. Therefore
`∫ (x² - y²/4) E = (x² + p² - 1/2) ∫ E`.

Not covered: the states `n ≥ 2` and the general Laguerre formula.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Polynomial

/-- **Wigner function of the first excited state.** For `φ(x) = x e^{-x²/2}` and `ħ = 1`,
`W(x,p) = (x² + p² - 1/2) e^{-x²-p²}/√π`. -/
theorem wigner_first_excited (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    wigner 1 φ x p =
      (((x ^ 2 + p ^ 2 - 1 / 2) * Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  sorry

/-- **The `n = 1` Laguerre formula.** For the normalised first excited state
`ψ(x) = √2 π^{-1/4} x e^{-x²/2}` and `ħ = 1`, `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`,
i.e. `-π⁻¹ L₁(2(x² + p²)) e^{-x²-p²}` with `L₁(u) = 1 - u`. -/
theorem wigner_first_excited_normalized (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ x : ℝ, ψ x =
      ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 ψ x p =
      (((2 * (x ^ 2 + p ^ 2) - 1) * Real.exp (-(x ^ 2) - p ^ 2) / Real.pi : ℝ) : ℂ) := by
  sorry

end Coelestis.QuantumDynamics
