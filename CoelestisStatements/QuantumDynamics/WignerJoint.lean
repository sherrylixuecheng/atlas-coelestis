import CoelestisStatements.QuantumDynamics.WignerWeyl

/-!
# Joint integrability of phase-space averages against the Wigner function (QD-13)

Theory. For a Schwartz state `ψ` and a polynomial symbol `f(x, p)`, the product `f · W` of the
symbol with the Wigner function is Lebesgue integrable on phase space `ℝ²`, so the phase-space
average `∫_{ℝ²} f W` is an honest double integral. By Fubini it equals both iterated integrals,
and by the Weyl correspondence of `WignerWeyl` it equals `⟨ψ, Ŵ(f) ψ⟩`.

Version (one degree of freedom). Schwartz states `ψ ∈ 𝓢(ℝ, ℂ)`, `ħ > 0`, polynomial symbols in
`ℂ[x, p]` (`PhaseSym`), Lebesgue measure on `ℝ × ℝ`. `Ŵ` is McCoy's symmetric ordering of
`x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)` (`ccrWeylQuant posOpS (momOpS ħ)`).

Results.
* `integrable_symbol_mul_wigner`: `f · W ∈ L¹(ℝ²)`.
* `integral_symbol_mul_wigner_prod`: `∫_{ℝ²} f W = ∫ (∫ f W dp) dx = ∫ (∫ f W dx) dp`.
* `integral_prod_symbol_mul_wigner`: `∫_{ℝ²} f W = ⟨ψ, Ŵ(f) ψ⟩`.

Proof sketch. `pᵇ W(x, ·)` is a rescaled inverse Fourier transform of `(iħ∂_y)ᵇ` of the
correlation `conj ψ(x + y/2) ψ(x - y/2)`, so `|p|ᵇ |W(x,p)|` is bounded by the `L¹` norm of a
binomial sum of products `u(x + y/2) v(x - y/2)` of Schwartz functions. Since
`|x|ᵃ ≤ |x + y/2|ᵃ + |x - y/2|ᵃ`, the weighted `L¹` norm `|x|ᵃ ∫ |u(x + y/2)| |v(x - y/2)| dy` is
bounded uniformly in `x`. Hence `|x|ᵃ |p|ᵇ |W| ≤ K` for all `a, b`, so `|xᵃ pᵇ W|` is dominated by
`K' (1 + x²)⁻¹ (1 + p²)⁻¹`; measurability of `W` on `ℝ²` comes from the parametric integral.
Linearity covers all polynomial symbols; `integral_prod` and `integral_prod_symm` give Fubini.

Not covered: non-polynomial symbols, mixed states (see `WignerMixed`), several degrees of
freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate LineDeriv Finset

/-! ### Joint integrability on phase space -/

/-- **Joint integrability.** For a Schwartz state and every polynomial symbol `f(x, p)`, the
function `f · W` is Lebesgue integrable on phase space `ℝ²`. -/
theorem integrable_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ => MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2) := by
  sorry

/-- **Fubini for phase-space averages.** The joint phase-space integral of `f · W` equals both
iterated integrals. -/
theorem integral_symbol_mul_wigner_prod (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) ∧
    (∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ p : ℝ, ∫ x : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wigner ħ ψ x p) := by
  sorry

/-- **Weyl correspondence as a phase-space integral.** `∫_{ℝ²} f W = ⟨ψ, Ŵ(f) ψ⟩` for every
polynomial symbol `f`, with `Ŵ` McCoy's ordering of `x̂` and `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
theorem integral_prod_symbol_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wigner ħ ψ z.1 z.2 =
      ∫ x, conj (ψ x) * ccrWeylQuant posOpS (momOpS ħ) f ψ x := by
  sorry

end Coelestis.QuantumDynamics
