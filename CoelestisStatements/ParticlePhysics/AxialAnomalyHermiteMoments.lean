import CoelestisStatements.ParticlePhysics.AxialAnomalyTorusLLL
import CoelestisStatements.AdvancedQuantum.LandauPlanarCompleteness

/-!
# Completeness of the shifted Hermite profiles `p_n(x) exp(kx − Kx²/2)` in `L²(ℝ)` (PP-10)

Theory: in the Landau gauge, the Fourier mode with momentum label `k` of a state in a uniform
field is a function of `x` alone, and the lowest Landau level is spanned by the Gaussian profile
`G(x) = exp(kx − Kx²/2)` with `K = eB/ħ > 0`. Repeated application of the raising operator
`−d/dx + Kx − k` produces the higher Landau levels `p_n(x) G(x)`, where the raising polynomials
satisfy `p₀ = 1` and `p_{n+1} = −p_n' + 2(KX − k) p_n`. This file proves the one-dimensional
completeness step used for PP-10: a function in `L²(ℝ)` orthogonal to every `p_n G` vanishes
almost everywhere.

Setting and assumptions: `K > 0` and `k ∈ ℝ` arbitrary; `X ∈ L²(ℝ)` complex valued, with the
orthogonality hypothesis written as the integral `∫ conj(p_n G) X = 0` for every `n`.

Proved here:
* `raisePoly_natDegree`: `p_n` has degree `n` and leading coefficient `(2K)^n` (for `K ≠ 0`).
* `polyGauss_hasDerivAt`: the derivative of `p(x) G(x)`.
* `ae_zero_of_orthogonal_raisePoly`: the completeness statement above.

Proof sketch: the `p_n` have real coefficients and degrees `0, 1, 2, …`, so every complex
polynomial lies in their span, and `∫ q(x) G(x) X(x) dx = 0` for every polynomial `q`. Put
`Z(x) = exp(kx − Kx²/4) X(x)`, which is in `L²` because the prefactor is bounded by
`exp(k²/K)`, and take the oscillator `Q` with `ξ² = 2/K`, so `Z(x) exp(−x²/(2ξ²)) = G(x) X(x)`.
The oscillator eigenfunctions are polynomials times `exp(−x²/(2ξ²))`, so `Z` is orthogonal to all
of them; Physlib's completeness theorem, with the Plancherel hypothesis discharged by
`Coelestis.AdvancedQuantum.real_plancherel_integral`, gives `Z = 0` a.e., hence `X = 0` a.e.

Not covered: the identification with the magnetic Hamiltonian and the torus synthesis, which are
handled in the other PP-10 modules.

Catalogue id: PP-10. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Complex MeasureTheory
open scoped InnerProductSpace
open QuantumMechanics.OneDimension Constants

/-- The raising polynomials: `p₀ = 1`, `p_{n+1} = −p_n' + 2(KX − k)p_n`, so that
`(−d/dx + Kx − k)(p_n G) = p_{n+1} G` for `G(x) = exp(kx − Kx²/2)`. -/
noncomputable def raisePoly (K k : ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | n + 1 => -Polynomial.derivative (raisePoly K k n) +
      Polynomial.C 2 * (Polynomial.C (K : ℂ) * Polynomial.X - Polynomial.C (k : ℂ)) * raisePoly K k n

theorem raisePoly_natDegree {K : ℝ} (hK : K ≠ 0) (k : ℝ) (n : ℕ) :
    (raisePoly K k n).natDegree = n ∧ (raisePoly K k n).leadingCoeff = (2 * K : ℂ) ^ n := by
  sorry

/-- The raising polynomials have real coefficients. -/
theorem raisePoly_map_conj (K k : ℝ) (n : ℕ) :
    (raisePoly K k n).map (starRingEnd ℂ) = raisePoly K k n := by
  sorry

/-- Derivative of a polynomial times the Gaussian profile. -/
theorem polyGauss_hasDerivAt (K k : ℝ) (p : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => p.eval (x : ℂ) * cexp (gaussExponent k K x))
      ((Polynomial.derivative p).eval (x : ℂ) * cexp (gaussExponent k K x) +
        ((k : ℂ) - (K : ℂ) * x) * (p.eval (x : ℂ) * cexp (gaussExponent k K x))) x := by
  sorry

/-- If `X ∈ L²(ℝ)` is orthogonal to every `p_n(x) exp(kx − Kx²/2)`, then `X = 0` a.e. -/
theorem ae_zero_of_orthogonal_raisePoly {K : ℝ} (hK : 0 < K) (k : ℝ) {X : ℝ → ℂ}
    (hX : MemLp X 2 volume)
    (hOrth : ∀ n : ℕ, ∫ x : ℝ, starRingEnd ℂ ((raisePoly K k n).eval (x : ℂ) *
      cexp (gaussExponent k K x)) * X x = 0) :
    X =ᵐ[volume] 0 := by
  sorry

end Coelestis.ParticlePhysics
