import CoelestisStatements.QuantumDynamics.WignerJoint

/-!
# Wigner functions of mixed states (QD-13)

Theory. A finite ensemble with weights `wᵢ` and Schwartz states `ψᵢ` has the density operator
`ρ = ∑ᵢ wᵢ |ψᵢ⟩⟨ψᵢ|` with kernel `ρ(a, b) = ∑ᵢ wᵢ ψᵢ(a) conj ψᵢ(b)`. Its Wigner function is
`W_ρ(x,p) = (2πħ)⁻¹ ∫ ρ(x - y/2, x + y/2) e^{ipy/ħ} dy`. It is the weighted sum of the
pure-state Wigner functions, is real, has the marginals `ρ(x, x)` and `∑ᵢ wᵢ |ψ̃ᵢ(p)|²`, gives
`Tr(ρ Ŵ(f))` as the phase-space average of any polynomial symbol `f`, and obeys the Moyal
equation when every component evolves under the same Hamiltonian.

Version (one degree of freedom). A finite index type `ι`, real weights `w : ι → ℝ`, states
`ψ : ι → 𝓢(ℝ, ℂ)`. The linear identities hold for any real weights; convexity (`wᵢ ≥ 0`,
`∑ wᵢ = 1`) and normalised components are assumed only where used (positivity and normalisation
of the position density). `Tr(ρ Ŵ(f))` is written as `∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩`. For the evolution the
weights are time independent and each component satisfies the hypotheses of
`moyal_evolution_wigner` with the same `Ĥ = p̂²/2m + V(x̂)`, `V` a real polynomial.

Results.
* `wignerMixed_eq_sum`: `W_ρ = ∑ᵢ wᵢ W_{ψᵢ}`; `wignerMixed_conj`: `W_ρ` is real.
* `integral_wignerMixed_momentum`, `densityKernel_diag`: `∫ W_ρ dp = ∑ᵢ wᵢ |ψᵢ(x)|² = ρ(x, x)`.
* `integral_wignerMixed_position`: `∫ W_ρ dx = ∑ᵢ wᵢ (2πħ)⁻¹ |𝓕ψᵢ(p/2πħ)|²`.
* `integral_integral_wignerMixed`, `integral_wignerMixed_momentum_nonneg`: normalisation and
  positivity of the position density of a convex mixture of normalised states.
* `integral_prod_symbol_mul_wignerMixed`, `integral_symbol_mul_wignerMixed`: `f · W_ρ ∈ L¹(ℝ²)`
  and `∫_{ℝ²} f W_ρ = ∫ (∫ f W_ρ dp) dx = ∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩`.
* `moyal_evolution_wignerMixed`: `∂ₜW_ρ = -(p/m) ∂ₓW_ρ + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW_ρ`.

Proof sketch. The kernel at `(x - y/2, x + y/2)` is `∑ᵢ wᵢ conj ψᵢ(x + y/2) ψᵢ(x - y/2)`, and each
term times the phase is integrable, so the integral splits. The marginals, the Weyl
correspondence (with the joint integrability of `WignerJoint`) and the evolution then follow
from the pure-state results by linearity. For the evolution, `∂ₓ` and `∂ₚᵏ` commute with the
finite sum because each `W_{ψᵢ}` is differentiable in `x` and smooth in `p` (it is a rescaled
inverse Fourier transform of a Schwartz function).

Not covered: density operators that are not finite mixtures of Schwartz states (general trace-class
`ρ`), time-dependent weights, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate Filter Topology Finset Polynomial

variable {ι : Type*} [Fintype ι]

/-- Kernel `ρ(a, b) = ∑ᵢ wᵢ ψᵢ(a) conj ψᵢ(b)` of the density operator `ρ = ∑ᵢ wᵢ |ψᵢ⟩⟨ψᵢ|`. -/
noncomputable def densityKernel (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (a b : ℝ) : ℂ :=
  ∑ i, (w i : ℂ) * (ψ i a * conj (ψ i b))

/-- Wigner function of the density operator with kernel `ρ`:
`W_ρ(x,p) = (2πħ)⁻¹ ∫ ρ(x - y/2, x + y/2) e^{ipy/ħ} dy`. -/
noncomputable def wignerMixed (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, densityKernel w ψ (x - y / 2) (x + y / 2) *
      Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)

/-- **The Wigner function of a mixture is the weighted sum of the pure-state Wigner functions.** -/
theorem wignerMixed_eq_sum (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wignerMixed ħ w ψ x p = ∑ i, (w i : ℂ) * wigner ħ (ψ i) x p := by
  sorry

/-- The Wigner function of a mixture is real. -/
theorem wignerMixed_conj (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x p : ℝ) :
    conj (wignerMixed ħ w ψ x p) = wignerMixed ħ w ψ x p := by
  sorry

/-- **Position marginal of a mixture.** `∫ W_ρ(x,p) dp = ρ(x, x) = ∑ᵢ wᵢ |ψᵢ(x)|²`. -/
theorem integral_wignerMixed_momentum (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (x : ℝ) :
    ∫ p, wignerMixed ħ w ψ x p = ((∑ i, w i * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- The position marginal is the diagonal of the density kernel. -/
theorem densityKernel_diag (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    densityKernel w ψ x x = ((∑ i, w i * ‖ψ i x‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **Momentum marginal of a mixture.** `∫ W_ρ(x,p) dx = ∑ᵢ wᵢ |ψ̃ᵢ(p)|²`. -/
theorem integral_wignerMixed_position (ħ : ℝ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wignerMixed ħ w ψ x p =
      ((∑ i, w i * ((2 * Real.pi * ħ)⁻¹ *
        ‖𝓕 (ψ i : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2) : ℝ) : ℂ) := by
  sorry

/-- **Normalisation.** For a convex mixture (`∑ wᵢ = 1`) of normalised states, the position
density integrates to `1`. -/
theorem integral_integral_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ) (ψ : ι → 𝓢(ℝ, ℂ))
    (hSum : ∑ i, w i = 1) (hNorm : ∀ i, ∫ x, ‖ψ i x‖ ^ 2 = 1) :
    ∫ x, ∫ p, wignerMixed ħ w ψ x p = 1 := by
  sorry

/-- For nonnegative weights the position density of a mixture is nonnegative. -/
theorem integral_wignerMixed_momentum_nonneg (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (hPos : ∀ i, 0 ≤ w i) (ψ : ι → 𝓢(ℝ, ℂ)) (x : ℝ) :
    0 ≤ (∫ p, wignerMixed ħ w ψ x p).re ∧ (∫ p, wignerMixed ħ w ψ x p).im = 0 := by
  sorry

/-- **Weyl correspondence for mixed states.** For every polynomial symbol `f`, `f · W_ρ` is
integrable on `ℝ²` and `∫_{ℝ²} f W_ρ = ∑ᵢ wᵢ ⟨ψᵢ, Ŵ(f) ψᵢ⟩ = Tr(ρ Ŵ(f))`. -/
theorem integral_prod_symbol_mul_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (ψ : ι → 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    Integrable (fun z : ℝ × ℝ =>
        MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2) ∧
    ∫ z : ℝ × ℝ, MvPolynomial.eval ![(z.1 : ℂ), (z.2 : ℂ)] f * wignerMixed ħ w ψ z.1 z.2 =
      ∑ i, (w i : ℂ) * ∫ x, conj (ψ i x) * ccrWeylQuant posOpS (momOpS ħ) f (ψ i) x := by
  sorry

/-- The same average as an iterated integral (`x` outside), by Fubini. -/
theorem integral_symbol_mul_wignerMixed (ħ : ℝ) (hħ : 0 < ħ) (w : ι → ℝ)
    (ψ : ι → 𝓢(ℝ, ℂ)) (f : PhaseSym) :
    ∫ x : ℝ, ∫ p : ℝ, MvPolynomial.eval ![(x : ℂ), (p : ℂ)] f * wignerMixed ħ w ψ x p =
      ∑ i, (w i : ℂ) * ∫ x, conj (ψ i x) * ccrWeylQuant posOpS (momOpS ħ) f (ψ i) x := by
  sorry

/-! ### Moyal evolution of mixtures -/

/-- **Moyal evolution of a mixed state.** If every component `t ↦ ψᵢ t` of the ensemble is
Schwartz-differentiable at `t` and solves `iħ ∂ₜψᵢ = Ĥ ψᵢ` for the same `Ĥ = p̂²/2m + V(x̂)`, with
time-independent weights, then `W_ρ` obeys the Moyal equation
`∂ₜW_ρ = -(p/m) ∂ₓW_ρ + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW_ρ`. -/
theorem moyal_evolution_wignerMixed (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (w : ι → ℝ) (ψ ψ' : ι → ℝ → 𝓢(ℝ, ℂ)) (t : ℝ)
    (hDeriv : ∀ i, Tendsto (fun s => (s - t)⁻¹ • (ψ i s - ψ i t)) (𝓝[≠] t) (𝓝 (ψ' i t)))
    (hSchr : ∀ i, (Complex.I * ħ) • ψ' i t = schrodingerHam ħ m V (ψ i t)) (x p : ℝ) :
    HasDerivAt (fun s => wignerMixed ħ w (fun i => ψ i s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wignerMixed ħ w (fun i => ψ i t) x' p) x +
        ∑ j ∈ range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wignerMixed ħ w (fun i => ψ i t) x p') p) t := by
  sorry

end Coelestis.QuantumDynamics
