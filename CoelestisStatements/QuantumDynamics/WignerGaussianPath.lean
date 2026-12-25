import Mathlib

/-!
# Gaussian wave packets as differentiable paths in Schwartz space (QD-13)

Theory. The Moyal evolution equation `moyal_evolution_wigner` takes as input a path `t ↦ ψ_t` of
Schwartz functions that is differentiable in the Schwartz topology. This module supplies such paths
for the Gaussian family `ψ_s(x) = λ(s) e^{-α(s)x² + w(s)x}`, which contains the harmonic-oscillator
coherent states (`α = 1/2`, `w(s) = a e^{-is}`) and the freely spreading packet
(`α(s) = 1/(2(1 + is))`, `w = 0`).

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`. The coefficients `α, w : ℝ → ℂ` are twice
differentiable with continuous second derivatives and `Re α(s) > 0` for every `s`; the prefactor
`λ` is differentiable at the time considered. Differentiability is in the Schwartz topology, in the
form used by `moyal_evolution_wigner`.

Results.
* `exists_schwartz_poly_gaussian`: `x ↦ q(x) e^{-αx² + wx}` is Schwartz for every complex
  polynomial `q` and `Re α > 0`.
* `gaussian_path_hasDeriv`: the path `ψ_s` above is differentiable at `t` in `𝓢(ℝ, ℂ)` with
  derivative `(λ'(t) + λ(t)(-α'(t)x² + w'(t)x)) e^{-α(t)x² + w(t)x}`.

Proof sketch. Every `x`-derivative of `q(x) e^{-αx² + wx}` is again of this form with
`q ↦ q' + (w - 2αx) q`; polynomial times `e^{-cx² + M|x|}` is bounded by the exponential series,
which gives the Schwartz bounds. For the path, the seminorm `(k, 0)` of the first-order Taylor
remainder is `O((s - t)²)` by the mean value inequality applied twice to `s ↦ e^{-α(s)x² + w(s)x}`,
uniformly in `x` because `Re α` and the derivatives of `α, w` are bounded on `[t - 1, t + 1]`.
Higher seminorms follow by induction on the number of `x`-derivatives: `d/dx` maps the family into
combinations of itself with coefficients `w(s)`, `-2α(s)`, and products with differentiable scalar
functions preserve the Taylor estimate. Estimates in all seminorms give convergence of difference
quotients in the Schwartz topology.

Not covered: Gaussian paths with `Re α` reaching zero, and paths outside the Gaussian family.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap Filter Topology Polynomial

/-! ### Polynomial times Gaussian -/

/-- **Polynomial times complex Gaussian is Schwartz.** For `Re α > 0` and a complex polynomial `q`,
`x ↦ q(x) e^{-αx² + wx}` is a Schwartz function. -/
theorem exists_schwartz_poly_gaussian (q : ℂ[X]) (α w : ℂ) (hα : 0 < α.re) :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = q.eval (x : ℂ) * Complex.exp (-α * (x : ℂ) ^ 2 + w * x) := by
  sorry

/-! ### Gaussian paths -/

/-- **Gaussian paths are differentiable in the Schwartz topology.** Let `α, w : ℝ → ℂ` be twice
differentiable with continuous second derivatives and `Re α > 0`, and let `λ` be differentiable at
`t`. Then `ψ_s(x) = λ(s) e^{-α(s)x² + w(s)x}` is differentiable at `t` in `𝓢(ℝ, ℂ)`, with
derivative `ψ'(x) = (λ'(t) + λ(t)(-α'(t)x² + w'(t)x)) e^{-α(t)x² + w(t)x}`. -/
theorem gaussian_path_hasDeriv (α α' α'' w w' w'' lam : ℝ → ℂ)
    (hα : ∀ s, HasDerivAt α (α' s) s) (hα' : ∀ s, HasDerivAt α' (α'' s) s)
    (hα'' : Continuous α'') (hw : ∀ s, HasDerivAt w (w' s) s)
    (hw' : ∀ s, HasDerivAt w' (w'' s) s) (hw'' : Continuous w'')
    (hpos : ∀ s, 0 < (α s).re) (t : ℝ) (lam' : ℂ) (hlam : HasDerivAt lam lam' t)
    (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ s x, ψ s x = lam s * Complex.exp (-α s * (x : ℂ) ^ 2 + w s * x))
    (ψ' : 𝓢(ℝ, ℂ))
    (hψ' : ∀ x : ℝ, ψ' x = (lam' + lam t * (-α' t * (x : ℂ) ^ 2 + w' t * x)) *
      Complex.exp (-α t * (x : ℂ) ^ 2 + w t * x)) :
    Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') := by
  sorry

end Coelestis.QuantumDynamics
