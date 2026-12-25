import CoelestisStatements.QuantumDynamics.WignerWeyl

/-!
# The free Schrödinger flow on Schwartz space and Moyal evolution of arbitrary states (QD-13)

Theory. The free Schrödinger equation `iħ ∂ₜψ = -(ħ²/2m) ψ''` is solved for every Schwartz initial
datum by the Fourier multiplier `U_t = 𝓕⁻¹ ∘ e^{-2π²iħtξ²/m} ∘ 𝓕` (Mathlib's convention
`𝓕f(ξ) = ∫ e^{-2πixξ} f(x) dx`, so `d/dx ↔ 2πiξ`). `U_t` maps `𝓢(ℝ, ℂ)` to itself continuously,
`U_0 = 1`, and `t ↦ U_t ψ` is differentiable in the Schwartz topology with derivative
`(iħ/2m) (U_t ψ)''`. Feeding this path into the Moyal evolution theorem gives the free Moyal
(Liouville) equation `∂ₜW = -(p/m) ∂ₓW` for the Wigner function of every Schwartz state.

Version (one degree of freedom). `ħ > 0`, `m ≠ 0`; states in `𝓢(ℝ, ℂ)`; `V = 0`; the derivative of
the path is the limit of difference quotients in the Schwartz topology, as required by
`moyal_evolution_wigner`.

Results.
* `chirp_hasTemperateGrowth`: `ξ ↦ e^{-icξ²}` has temperate growth, so multiplication by it is a
  continuous linear map of `𝓢(ℝ, ℂ)` (Mathlib's `smulLeftCLM`).
* `freeFlow`: `U_t = fourierMultiplierCLM ℂ (ξ ↦ e^{-2π²iħtξ²/m})`; `freeFlow_zero`: `U_0 ψ = ψ`.
* `freeFlow_hasDeriv`: `(s - t)⁻¹ (U_s ψ - U_t ψ) → (iħ/2m) (U_t ψ)''` in `𝓢(ℝ, ℂ)`.
* `freeFlow_solves_schrodinger`: `iħ ∂ₜ U_t ψ = Ĥ₀ U_t ψ` with `Ĥ₀ = schrodingerHam ħ m 0`.
* `moyal_free_flow`: `∂ₜ W[U_t ψ](x,p) = -(p/m) ∂ₓ W[U_t ψ](x,p)` for every `ψ ∈ 𝓢(ℝ, ℂ)`.

Proof sketch. Write `M_c` for multiplication by `e^{-icξ²}` and `Z` for multiplication by `-iξ²`.
With `E_c Φ = M_c Φ - Φ - c ZΦ`, the bound `|e^{iθ} - 1 - iθ| ≤ 2θ²` gives the weighted sup bound
`‖ξ^k E_c Φ‖ ≤ 2c² ‖ξ^{k+4} Φ‖`; the identity
`(E_c Φ)' = E_c(Φ') - 2ic E_c(ξΦ) - 2c² ξ³Φ` and induction on the number of derivatives give
`seminorm_{k,n}(E_c Φ) ≤ C c²` for `|c| ≤ 1`. Hence `c⁻¹(M_c Φ - Φ) → ZΦ` in `𝓢`. Since
`M_{c+c'} = M_c M_{c'}` and `𝓕⁻¹` is continuous, the difference quotients of `U_t ψ` converge to
`𝓕⁻¹(κ Z 𝓕 U_t ψ)`, `κ = 2π²ħ/m`; Mathlib's `lineDeriv_eq_fourierMultiplierCLM` identifies this with
`(iħ/2m)(U_t ψ)''`.

Not covered: flows for nonzero potentials (in particular the oscillator flow for general data),
free transport `W_t(x,p) = W_0(x - pt/m, p)` for general data as a closed formula, unitarity of `U_t`
in `L²`, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap Filter Topology Polynomial FourierTransform LineDeriv

/-! ### The chirp multiplier -/

/-- The chirp `ξ ↦ e^{-icξ²}`. -/
noncomputable def chirp (c ξ : ℝ) : ℂ := Complex.exp (Complex.I * ((-(c * ξ ^ 2) : ℝ) : ℂ))

/-- **The chirp has temperate growth.** -/
theorem chirp_hasTemperateGrowth (c : ℝ) : (chirp c).HasTemperateGrowth := by
  sorry

/-! ### The free flow -/

/-- The free Schrödinger propagator `U_t = 𝓕⁻¹ ∘ e^{-2π²iħtξ²/m} ∘ 𝓕` on `𝓢(ℝ, ℂ)`. -/
noncomputable def freeFlow (ħ m t : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  fourierMultiplierCLM ℂ (chirp (2 * Real.pi ^ 2 * ħ / m * t))

/-- **Initial condition.** `U_0 ψ = ψ`. -/
theorem freeFlow_zero (ħ m : ℝ) (ψ : 𝓢(ℝ, ℂ)) : freeFlow ħ m 0 ψ = ψ := by
  sorry

/-- **The free flow is differentiable in the Schwartz topology.** For `m ≠ 0`, the difference
quotients `(s - t)⁻¹ (U_s ψ - U_t ψ)` converge in `𝓢(ℝ, ℂ)` to `(iħ/2m) (U_t ψ)''`. -/
theorem freeFlow_hasDeriv (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t)
      (𝓝 ((Complex.I * ħ / (2 * m)) •
        derivCLM ℂ ℂ (derivCLM ℂ ℂ (freeFlow ħ m t ψ)))) := by
  sorry

/-- **The free flow solves the Schrödinger equation.** For `ħ > 0`, `m ≠ 0` and every Schwartz
initial datum `ψ`, the path `t ↦ U_t ψ` is differentiable in the Schwartz topology and its derivative
`ψ'` satisfies `iħ ψ' = Ĥ₀ U_t ψ`, `Ĥ₀ = p̂²/2m`. -/
theorem freeFlow_solves_schrodinger (ħ m : ℝ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ),
      Tendsto (fun s => (s - t)⁻¹ • (freeFlow ħ m s ψ - freeFlow ħ m t ψ)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m 0 (freeFlow ħ m t ψ) := by
  sorry

/-- **Moyal evolution of an arbitrary Schwartz state under the free flow.** For `ħ > 0`, `m ≠ 0`
and every `ψ ∈ 𝓢(ℝ, ℂ)`, the Wigner function of `U_t ψ` satisfies the free Moyal (Liouville)
equation `∂ₜW = -(p/m) ∂ₓW`. -/
theorem moyal_free_flow (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (freeFlow ħ m s ψ) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (freeFlow ħ m t ψ) x' p) x) t := by
  sorry

end Coelestis.QuantumDynamics
