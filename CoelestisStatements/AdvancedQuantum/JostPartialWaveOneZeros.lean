import CoelestisStatements.AdvancedQuantum.JostPartialWaveOne

/-!
# QA-07 · Upper-half-plane zeros of the `ℓ = 1` Jost function

**Theory.** For the `p`-wave radial equation `-φ'' + (2/r² + V) φ = k² φ` with a real potential
supported in `[0, R]`, the zeros of the `ℓ = 1` Jost function `F₁` (`jostFunction1_differentiable`) in the open upper
half-plane are the bound states: they lie on the imaginary axis `k = iκ`, with binding energy
`κ² < max |V|`; each is simple; and there are finitely many. These are two of the three remaining
hypotheses of the conditional `ℓ = 1` Levinson count `jostFunction1_levinson`, which therefore holds assuming only
the high-energy limit `F₁ → -1` (`jostFunction1_levinson_of_tendsto`).

**Setting and assumptions.** `0 < R`; `V : ℝ → ℂ` continuous on `[0, R]` and real there
(`(V r).im = 0`). Values of `V` outside `[0, R]` are not used.

**Proof sketch.** All arguments use only the energy Wronskian
`φ_{k₁}(R) φ'_{k₂}(R) - φ'_{k₁}(R) φ_{k₂}(R) = (k₁² - k₂²) ∫₀ᴿ φ_{k₁} φ_{k₂}` (boundary term at `0`
vanishes since `φ ~ r²`), the reflection `conj φ_k = φ_{k̄}` and the explicit exterior solution
`f₁ = e^{ikr}(k + i/r)`. Write `a = φ_k(R)`, `c = k + i/R`; a zero means
`a · i(kc - 1/R²) = φ'_k(R) c`.
* *Imaginary axis.* With `k₁ = k̄`, `k₂ = k`, the Wronskian and the zero condition give
  `2 Re k · (|a|² (|c|² - 1/R²) + 2 Im k · ‖φ_k‖² |c|²) = 0`; the bracket is positive for
  `Im k > 0`, so `Re k = 0`.
* *Simplicity.* Differentiating the Wronskian with `k₁ = k` at `k₂ = k` and the product rule give
  `a f₁(R) · 3i F₁'(k) = 2k ∫φ_k² f₁(R)² + a² (f₁ ∂ₖf₁' - f₁' ∂ₖf₁)(R)`. At `k = iκ`, where `φ` is
  real, this equals `-i e^{-2κR} (2κ ∫φ² (κ + 1/R)² + a² (κ² + 2κ/R)) ≠ 0`.
* *Energy bound.* `g = Re(φ̄ φ')` has `g' = |φ'|² + (2/r² + V + κ²)|φ|²`, nonnegative when
  `κ² ≥ max|V|` and positive near `0`, so `g(R) > 0`; but the zero condition gives
  `g(R) = -|a|² (κ² + κ/R + 1/R²)/(κ + 1/R) ≤ 0`.
* *Finiteness.* The zeros lie in a compact disc, `F₁` is entire and `F₁(1) ≠ 0` (`jostFunction1_ne_zero_of_pos`); an
  infinite set of zeros would accumulate, so `F₁ ≡ 0` by the identity theorem.

**Not covered.** The high-energy limit `F₁ → -1` in the closed upper half-plane, still a
hypothesis of `jostFunction1_levinson_of_tendsto`; general `ℓ ≥ 2`; potentials without compact support.

Catalogue: partial QA-07 (unnumbered `jostFunction1_upper_zero_bound_state`, `jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`, `jostFunction1_levinson_of_tendsto`). Statement file (proofs are `sorry`). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Set Complex Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Coelestis.AdvancedQuantum

/-- **Upper-half-plane zeros of `F₁` are bound states.** For `R > 0` and a real
potential continuous on `[0, R]`, a zero `k` of the `ℓ = 1` Jost function with `Im k > 0` lies on
the imaginary axis (`Re k = 0`, so `k = iκ` and the energy `k² = -κ²` is real and negative), and
its binding energy is below any bound `M` of `|V|` on `[0, R]`: `κ² < M`. -/
theorem jostFunction1_upper_zero_bound_state (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) {k : ℂ}
    (hk : 0 < k.im) (hZero : jostFunction1 R V k = 0) :
    k.re = 0 ∧ ∀ M : ℝ, (∀ r ∈ Icc 0 R, ‖V r‖ ≤ M) → k.im ^ 2 < M := by
  sorry

/-- **Upper-half-plane zeros of `F₁` are simple.** For `R > 0` and a real potential
continuous on `[0, R]`, every zero of the `ℓ = 1` Jost function with `Im k > 0` is simple. -/
theorem jostFunction1_upper_zero_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) (k : ℂ)
    (hk : 0 < k.im) (hZero : jostFunction1 R V k = 0) :
    deriv (jostFunction1 R V) k ≠ 0 := by
  sorry

/-- **Finitely many bound states.** For `R > 0` and a real potential continuous on
`[0, R]`, the `ℓ = 1` Jost function has only finitely many zeros in the open upper half-plane. -/
theorem jostFunction1_upper_zeros_finite (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0) :
    Set.Finite {k : ℂ | 0 < k.im ∧ jostFunction1 R V k = 0} := by
  sorry

/-- **Levinson's theorem for `ℓ = 1`, compact support, assuming only the high-energy
limit.** For `R > 0` and a real potential continuous on `[0, R]`, if `F₁ → -1` at infinity in the
closed upper half-plane, then any continuous argument `θ` of `F₁` on `(0, ∞)` satisfies
`θ(∞) - θ(0+) = π · #{k : Im k ≥ 0, F₁(k) = 0}`. Finiteness and simplicity of the
upper-half-plane zeros (`jostFunction1_upper_zero_simple`, `jostFunction1_upper_zeros_finite`) are proved, not assumed. -/
theorem jostFunction1_levinson_of_tendsto (R : ℝ) (V : ℝ → ℂ) (hR : 0 < R)
    (hV : ContinuousOn V (Icc 0 R)) (hReal : ∀ r ∈ Icc 0 R, (V r).im = 0)
    (hlim : Tendsto (jostFunction1 R V) (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im})
      (𝓝 (-1)))
    (θ : ℝ → ℝ) (hθc : ContinuousOn θ (Ioi 0))
    (hθ : ∀ k : ℝ, 0 < k → jostFunction1 R V k = ‖jostFunction1 R V k‖ * exp (θ k * I)) :
    ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
      θ₁ - θ₀ = π * (Set.ncard {k : ℂ | 0 ≤ k.im ∧ jostFunction1 R V k = 0} : ℝ) := by
  sorry

end Coelestis.AdvancedQuantum
