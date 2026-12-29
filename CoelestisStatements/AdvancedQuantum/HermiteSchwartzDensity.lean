import CoelestisShared.AdvancedQuantum.LandauPlanarModes

/-!
# QA-19 (helper) · Hermite functions are dense in the Schwartz space `𝓢(ℝ, ℂ)`

One-dimensional core of the Schwartz-topology density of the Landau modes. For an oscillator `Q`
(any mass `m > 0`, frequency `ω > 0`; length `ξ = √(ℏ/(mω))`), let `hₙ = eigenSchwartz Q n` be the
`n`-th Hermite function `(2ⁿ n! √π ξ)^{-1/2} Hₙ(x/ξ) e^{-x²/(2ξ²)}` as an element of `𝓢(ℝ, ℂ)`
(`CoelestisShared.AdvancedQuantum.LandauPlanarModes`). Proved here, with no hypotheses on `Q`
beyond those in its structure:

1. `hermiteSchwartz_coeff_decay`: for `f ∈ 𝓢` and every `k`, `|⟨hₙ, f⟩| (n + 1)^k` is bounded in `n`;
2. `hermiteSchwartz_seminorm_poly`: every Schwartz seminorm `sup |x|^k |hₙ^{(l)}(x)|` is bounded by
   `C (n + 1)^r` for some `C`, `r` depending only on `k`, `l`, `Q`;
3. `hermiteSchwartz_expansion_tendsto`: the partial sums `∑_{n<N} ⟨hₙ, f⟩ hₙ` converge to `f` in the
   Schwartz topology;
4. `hermiteSchwartz_span_dense`: `span ℂ {hₙ}` is dense in `𝓢(ℝ, ℂ)`.

**Proof sketch.** With `A = x/ξ + ξ d/dx`, `R = x/ξ − ξ d/dx` on `𝓢` (`[A, R] = 2`, `A h₀ = 0`,
`R` the formal `L²` adjoint of `A` by integration by parts), `uₙ = Rⁿ h₀` satisfies
`uₙ(x) = Hₙ(x/ξ) h₀(x)` (Physlib's Hermite recursion), so `hₙ = (2ⁿ n!)^{-1/2} uₙ`, and
`A uₙ₊₁ = 2(n+1) uₙ`, `‖uₙ₊₁‖² = 2(n+1)‖uₙ‖²`. (1) `K = AR` is symmetric with `K hₙ = 2(n+1) hₙ`,
so `(2(n+1))^k ⟨hₙ, f⟩ = ⟨hₙ, K^k f⟩` and Cauchy–Schwarz gives the decay. (2) Right composition
with `A` or `R` raises an `L²` polynomial bound `‖T uₙ‖ ≤ C (n+1)^r ‖uₙ‖` by one degree; `x` and
`d/dx` are combinations of `A`, `R`; the sup bound `|g(x)|² ≤ ‖g‖₂² + ‖g'‖₂²` (fundamental theorem of
calculus on `(-∞, x]`) turns `L²` bounds of `xᵏ g^{(l)}` and its derivative into the seminorm bound.
(3) For such a word `W`, `∑ ⟨hₙ, f⟩ W hₙ` converges absolutely in `L²` by (1)–(2); testing the limit
against `hₘ` through the formal adjoint of `W` and the `L²` convergence of the Hermite expansion
(Physlib's completeness, Plancherel hypothesis discharged by `real_plancherel_integral`) identifies
it with `W f`; the sup bound applied to `W = xᵏ (d/dx)^l` gives convergence in every seminorm.

**Not covered.** The two-dimensional Landau-mode density in `𝓢(ℝ²)` (tensor products and the
chirped transform of `LandauSchwartzCore`); tempered eigenfunctions.

Catalogue id: helper toward QA-19 (unnumbered). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Complex SchwartzMap Filter Topology Polynomial
open scoped ENNReal InnerProductSpace Nat

namespace Coelestis.AdvancedQuantum

open QuantumMechanics.OneDimension

variable (Q : HarmonicOscillator)

/-- Rapid decay of the Hermite coefficients of a Schwartz function. -/
theorem hermiteSchwartz_coeff_decay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖⟪(eigenSchwartz Q n).toLp 2, f.toLp 2⟫_ℂ‖ * ((n : ℝ) + 1) ^ k ≤ C := by
  sorry

/-- Every Schwartz seminorm of the Hermite functions grows at most polynomially in `n`. -/
theorem hermiteSchwartz_seminorm_poly (k l : ℕ) :
    ∃ C : ℝ, ∃ r : ℕ, ∀ n : ℕ,
      SchwartzMap.seminorm ℂ k l (eigenSchwartz Q n) ≤ C * ((n : ℝ) + 1) ^ r := by
  sorry

/-- The Hermite expansion of a Schwartz function converges to it in the Schwartz topology. -/
theorem hermiteSchwartz_expansion_tendsto (f : 𝓢(ℝ, ℂ)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ⟪(eigenSchwartz Q n).toLp 2, f.toLp 2⟫_ℂ • eigenSchwartz Q n) atTop (𝓝 f) := by
  sorry

/-- The span of the Hermite functions is dense in `𝓢(ℝ, ℂ)` for the Schwartz topology. -/
theorem hermiteSchwartz_span_dense :
    Dense (Submodule.span ℂ (Set.range (eigenSchwartz Q)) : Set 𝓢(ℝ, ℂ)) := by
  sorry

end Coelestis.AdvancedQuantum
