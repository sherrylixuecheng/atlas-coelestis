import CoelestisStatements.QuantumDynamics.WignerGaussian
import CoelestisStatements.QuantumDynamics.WignerGaussianPath

/-!
# Gaussian states and coherent states of general mass, frequency and `ħ`: Wigner functions (QD-13)

Theory. Every Gaussian state `φ(x) = λ e^{-αx² + wx}` (`Re α > 0`) has a Gaussian Wigner function,
obtained in closed form from the Fourier transform of a Gaussian. For the harmonic oscillator
`Ĥ = p̂²/2m + mω²x̂²/2`, the coherent state centred on the classical trajectory
`x_c(t) = x₀ cos ωt + p₀/(mω) sin ωt`, `p_c(t) = p₀ cos ωt - mωx₀ sin ωt`,
`ψ_t(x) = (mω/πħ)^{1/4} exp(-(mω/2ħ)(x - x_c)² + i p_c (x - x_c/2)/ħ - iωt/2)`,
solves the Schrödinger equation, and its Wigner function
`W_t(x,p) = (πħ)⁻¹ exp(-(mω/ħ)(x - x_c)² - (p - p_c)²/(mωħ))` is carried rigidly along the
classical phase-space flow.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `ħ, m, ω > 0` and `x₀, p₀` real;
`Ĥ = schrodingerHam ħ m (mω²/2 · x²)`; differentiability of the path is in the Schwartz topology,
as required by `moyal_evolution_wigner`.

Results.
* `schrodingerHam_quad_gauss`: `Ĥ` applied to a Gaussian, for the potential `k x²`.
* `wigner_gaussian_state`: for `φ = λ e^{-αx² + wx}` with `a = Re α > 0`,
  `W(x,p) = |λ|²/(2πħ) · √(2π/a) · exp(-2a x² + 2 Re w · x - (p/ħ + 2 Im α · x - Im w)²/(2a))`.
* `exists_coherentState_path`, `coherentState_solves_schrodinger`: the coherent state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving `iħ ∂ₜψ = Ĥψ`.
* `wigner_coherentState`: the closed-form Wigner function above.
* `wigner_coherentState_flow`: `W_t(x,p) = W_0(x cos ωt - p sin ωt/(mω), p cos ωt + mωx sin ωt)`,
  the Wigner function transported by the classical flow.
* `coherentState_moyal`: the Moyal evolution theorem on this path gives the Liouville equation
  `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`.

Proof sketch. The Wigner correlation of a Gaussian is `|λ|² e^{-2ax² + 2 Re w x}` times
`e^{iTy - ay²/2}` with `T = p/ħ + 2 Im α x - Im w`; Mathlib's `fourierIntegral_gaussian` evaluates
the `y`-integral. The coherent state is `λ(t) e^{-κx² + w(t)x}` with `κ = mω/2ħ`,
`w = 2κx_c + i p_c/ħ`, so `gaussian_path_hasDeriv` gives Schwartz-topology differentiability; the
Schrödinger equation is checked pointwise from `x_c' = p_c/m`, `p_c' = -mω²x_c` and
`(e^{-κx² + wx})'' = ((w - 2κx)² - 2κ) e^{-κx² + wx}`.

Not covered: squeezed states (see `WignerSqueezed`), general initial data (no
Schrödinger flow on all of `𝓢(ℝ, ℂ)` is constructed), and several degrees of freedom.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### The Wigner function of a general Gaussian -/

/-- **Wigner function of a Gaussian state.** For `φ(x) = λ e^{-αx² + wx}` with `a = Re α > 0` and
`ħ > 0`, `W(x,p) = |λ|²/(2πħ) √(2π/a) exp(-2ax² + 2 Re w x - (p/ħ + 2 Im α x - Im w)²/(2a))`. (The
identity holds for every real `ħ`, with Lean's `ħ⁻¹ = 0` at `ħ = 0`.) -/
theorem wigner_gaussian_state (ħ : ℝ) (lam α w : ℂ) (hα : 0 < α.re)
    (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = lam * Complex.exp (-α * (x : ℂ) ^ 2 + w * x))
    (x p : ℝ) :
    wigner ħ φ x p =
      ((‖lam‖ ^ 2 / (2 * Real.pi * ħ) * Real.sqrt (2 * Real.pi / α.re) *
        Real.exp (-2 * α.re * x ^ 2 + 2 * w.re * x -
          (p / ħ + 2 * α.im * x - w.im) ^ 2 / (2 * α.re)) : ℝ) : ℂ) := by
  sorry

/-! ### The Schrödinger operator on Gaussians, general `ħ`, `m` -/

/-- **The Schrödinger operator on Gaussians.** For `ψ = c e^{-αx² + wx}` and the potential `k x²`,
`Ĥψ = (ħ²(2α - (w - 2αx)²)/(2m) + k x²) ψ`. -/
theorem schrodingerHam_quad_gauss (ħ m k : ℝ) (φ : 𝓢(ℝ, ℂ)) (c α w : ℂ)
    (hφ : ∀ y : ℝ, φ y = c * Complex.exp (-α * (y : ℂ) ^ 2 + w * y)) (z : ℝ) :
    schrodingerHam ħ m (C k * X ^ 2) φ z =
      (((2 * m : ℝ) : ℂ)⁻¹ * (ħ : ℂ) ^ 2 * (2 * α - (w - 2 * α * z) ^ 2) + (k : ℂ) * (z : ℂ) ^ 2) *
        φ z := by
  sorry

/-! ### Coherent states of the oscillator `p²/2m + mω²x²/2` -/

/-- Classical position `x_c(t) = x₀ cos ωt + p₀/(mω) sin ωt`. -/
noncomputable def classicalX (m ω x₀ p₀ t : ℝ) : ℝ :=
  x₀ * Real.cos (ω * t) + p₀ / (m * ω) * Real.sin (ω * t)

/-- Classical momentum `p_c(t) = p₀ cos ωt - mωx₀ sin ωt`. -/
noncomputable def classicalP (m ω x₀ p₀ t : ℝ) : ℝ :=
  p₀ * Real.cos (ω * t) - m * ω * x₀ * Real.sin (ω * t)

/-- The oscillator coherent state
`ψ_t(x) = (mω/πħ)^{1/4} exp(-(mω/2ħ)(x - x_c)² + i p_c (x - x_c/2)/ħ - iωt/2)`. -/
noncomputable def coherentStateWave (ħ m ω x₀ p₀ t x : ℝ) : ℂ :=
  (((m * ω / (Real.pi * ħ)) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-((m * ω / (2 * ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((classicalP m ω x₀ p₀ t * (x - classicalX m ω x₀ p₀ t / 2) / ħ -
        ω * t / 2 : ℝ) : ℂ))

section Coherent

variable (ħ m ω x₀ p₀ : ℝ)

variable {ħ m ω}

/-- **The coherent state is a path of Schwartz functions.** -/
theorem exists_coherentState_path (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x := by
  sorry

/-- **The coherent state solves the Schrödinger equation.** For `ħ, m, ω > 0` and
`V = mω²x²/2`, the coherent state is differentiable in the Schwartz topology at every `t`, and its
derivative `ψ'` satisfies `iħ ψ' = Ĥ ψ_t`. -/
theorem coherentState_solves_schrodinger (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω)
    (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ħ) • ψ' = schrodingerHam ħ m (C (m * ω ^ 2 / 2) * X ^ 2) (ψ t) := by
  sorry

/-- **Wigner function of the coherent state.**
`W_t(x,p) = (πħ)⁻¹ exp(-(mω/ħ)(x - x_c(t))² - (p - p_c(t))²/(mωħ))`, a Gaussian centred on the
classical trajectory. -/
theorem wigner_coherentState (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p =
      ((Real.exp (-(m * ω / ħ) * (x - classicalX m ω x₀ p₀ t) ^ 2 -
        (p - classicalP m ω x₀ p₀ t) ^ 2 / (m * ω * ħ)) / (Real.pi * ħ) : ℝ) : ℂ) := by
  sorry

/-- **Classical transport of the coherent-state Wigner function.** The Wigner function at time `t`
is the initial one composed with the inverse classical flow:
`W_t(x,p) = W_0(x cos ωt - p sin ωt/(mω), p cos ωt + mωx sin ωt)`. -/
theorem wigner_coherentState_flow (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    wigner ħ (ψ t) x p = wigner ħ (ψ 0)
      (x * Real.cos (ω * t) - p * Real.sin (ω * t) / (m * ω))
      (p * Real.cos (ω * t) + m * ω * x * Real.sin (ω * t)) := by
  sorry

/-- **Moyal evolution of the coherent state is the classical Liouville flow.** On the coherent-state
path the Moyal evolution theorem (`V = mω²x²/2`) gives `∂ₜW = -(p/m) ∂ₓW + mω²x ∂ₚW`. -/
theorem coherentState_moyal (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentStateWave ħ m ω x₀ p₀ t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner ħ (ψ s) x p)
      (-((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ (ψ t) x' p) x +
        ((m * ω ^ 2 * x : ℝ) : ℂ) * deriv (fun p' => wigner ħ (ψ t) x p') p) t := by
  sorry

end Coherent

end Coelestis.QuantumDynamics
