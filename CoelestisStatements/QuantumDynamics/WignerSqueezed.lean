import CoelestisStatements.QuantumDynamics.WignerGaussianFamily

/-!
# Squeezed states of the harmonic oscillator: Schrödinger dynamics and Wigner function (QD-13)

Theory. For `Ĥ = p̂²/2m + mω²x̂²/2` and `κ = mω/2ħ`, the squeezed vacuum with initial state
`ψ_0(x) = (2β/π)^{1/4} e^{-βx²}` (`β > 0`; `β = κ` is the ground state) evolves as
`ψ_t(x) = (2β/π)^{1/4} √κ e^{-iωt/2} B(t)^{-1/2} exp(-κ M(t)/B(t) · x²)` with
`E = e^{-2iωt}`, `B = (κ + β)/2 + (κ - β)/2 · E`, `M = (κ + β)/2 - (κ - β)/2 · E`.
Its Wigner function is the initial Gaussian `(πħ)⁻¹ exp(-2βx² - p²/(2βħ²))` carried by the
classical flow, so the squeezing ellipse rotates in phase space at frequency `ω` (and the position
width "breathes" at `2ω`).

Version (one degree of freedom). `ħ, m, ω, β > 0`; states in `𝓢(ℝ, ℂ)`;
`Ĥ = schrodingerHam ħ m (mω²/2 · x²)`; differentiability in the Schwartz topology. The square
root `B^{-1/2}` is the principal branch; `Re B > 0` for all `t`, so it is smooth in `t`.
`E` is written as `cos 2ωt - i sin 2ωt`.

Results.
* `squeeze_riccati`: `α(t) = κM(t)/B(t)` solves the Riccati equation `α' = -(iω/κ)(α² - κ²)`,
  `α(0) = β`.
* `exists_squeezed_path`, `squeezed_solves_schrodinger`: the squeezed state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving `iħ ∂ₜψ = Ĥψ`.
* `wigner_squeezed`: `W_t(x,p) = (πħ)⁻¹ exp(-2β X² - P²/(2βħ²))` with
  `X = x cos ωt - p sin ωt/(mω)`, `P = p cos ωt + mωx sin ωt`.
* `squeezed_moyal`: the Moyal evolution theorem on this path gives
  `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`.

Proof sketch. The state is `λ(t) e^{-α(t)x²}` with `α = κM/B`; from `E' = -2iωE`,
`B + M = κ + β` and `B - M = (κ - β)E`, one gets `α' = iωκ(κ² - β²)E/B²` and
`α'' = 2ω²κ(κ² - β²)EM/B³`, and `Re α = κ²β/|B|² > 0` because `|E| = 1`. So
`gaussian_path_hasDeriv` applies, and the Schrödinger equation reduces to the Riccati equation
`α' = -(2iħ/m)(α² - κ²)` and `λ'/λ = -iħα/m`, both ring identities in `E`. The Wigner function
follows from `wigner_gaussian_state`; `|λ|² √(2π/Re α) = 2`, and the exponent equals the rotated
initial one by `cos² + sin² = 1`.

Not covered: displaced squeezed states (squeezing plus a coherent displacement), squeezed states
of the free particle, and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-- `E(t) = e^{-2iωt}`. -/
noncomputable def squeezeE (ω t : ℝ) : ℂ :=
  Complex.exp (-(2 * Complex.I * ((ω * t : ℝ) : ℂ)))

/-- `B(t) = (κ + β)/2 + (κ - β)/2 · E(t)`. -/
noncomputable def squeezeB (κ β ω t : ℝ) : ℂ :=
  (((κ + β) / 2 : ℝ) : ℂ) + (((κ - β) / 2 : ℝ) : ℂ) * squeezeE ω t

/-- `M(t) = (κ + β)/2 - (κ - β)/2 · E(t)`. -/
noncomputable def squeezeM (κ β ω t : ℝ) : ℂ :=
  (((κ + β) / 2 : ℝ) : ℂ) - (((κ - β) / 2 : ℝ) : ℂ) * squeezeE ω t

/-- The squeezed oscillator state with `κ = mω/2ħ` and initial width parameter `β`:
`ψ_t(x) = (2β/π)^{1/4} √κ e^{-iωt/2} B(t)^{-1/2} exp(-κ M(t)/B(t) · x²)`. -/
noncomputable def squeezedWave (ħ m ω β t x : ℝ) : ℂ :=
  (((2 * β / Real.pi) ^ (1 / 4 : ℝ) * Real.sqrt (m * ω / (2 * ħ)) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * ((ω * t / 2 : ℝ) : ℂ))) *
    squeezeB (m * ω / (2 * ħ)) β ω t ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-(((m * ω / (2 * ħ) : ℝ) : ℂ) * squeezeM (m * ω / (2 * ħ)) β ω t /
      squeezeB (m * ω / (2 * ħ)) β ω t) * (x : ℂ) ^ 2)

/-- **The Riccati equation of the squeezed state.** `α(t) = κ M(t)/B(t)` solves
`α' = -(iω/κ)(α² - κ²)` (that is, `α' = -(2iħ/m)(α² - κ²)` for `κ = mω/2ħ`) with `α(0) = β`. -/
theorem squeeze_riccati {κ β : ℝ} (ω : ℝ) (hκ : 0 < κ) (hβ : 0 < β) (t : ℝ) :
    HasDerivAt (fun s => (κ : ℂ) * squeezeM κ β ω s / squeezeB κ β ω s)
      (-(Complex.I * ω / κ) *
        (((κ : ℂ) * squeezeM κ β ω t / squeezeB κ β ω t) ^ 2 - (κ : ℂ) ^ 2)) t ∧
    (κ : ℂ) * squeezeM κ β ω 0 / squeezeB κ β ω 0 = β := by
  sorry

/-! ### The squeezed state solves the Schrödinger equation -/

section Squeezed

variable {ħ m ω β : ℝ}

/-- **The squeezed state is a path of Schwartz functions.** -/
theorem exists_squeezed_path (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = squeezedWave ħ m ω β t x := by
  sorry

/-- **The squeezed state solves the Schrödinger equation.** For `ħ, m, ω, β > 0` and
`V = mω²x²/2`, the squeezed state is differentiable in the Schwartz topology at every `t`, and its
derivative `ψ'` satisfies `iħ ψ' = Ĥ ψ_t`. -/
theorem squeezed_solves_schrodinger (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m (C (m * ω ^ 2 / 2) * X ^ 2) (ψ t) := by
  sorry

/-- **Wigner function of the squeezed state.** `W_t(x,p) = (πħ)⁻¹ exp(-2β X² - P²/(2βħ²))` with
`X = x cos ωt - p sin ωt/(mω)` and `P = p cos ωt + mωx sin ωt`: the initial squeezed Gaussian
carried by the classical flow. -/
theorem wigner_squeezed (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-2 * β * (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω)) ^ 2 -
        (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) ^ 2 / (2 * β * ħ ^ 2)) /
          (Real.pi * ħ) : ℝ) : ℂ) := by
  sorry

/-- **Moyal evolution of the squeezed state.** On the squeezed-state path the Moyal
evolution theorem (`V = mω²x²/2`) gives the Liouville equation
`∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem squeezed_moyal (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hβ : 0 < β) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = squeezedWave ħ m ω β t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  sorry

end Squeezed

end Coelestis.QuantumDynamics
