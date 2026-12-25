import CoelestisStatements.QuantumDynamics.WignerGaussian
import CoelestisStatements.QuantumDynamics.WignerGaussianPath

/-!
# Coherent states, the free packet and the first excited state: Wigner dynamics (QD-13)

Theory. Closed-form solutions of the Schrödinger equation show the Moyal evolution equation at
work beyond stationary states. With `ħ = m = 1`:
* the harmonic-oscillator coherent state
  `ψ_t(x) = π^{-1/4} exp(-(x - a cos t)²/2 - i a sin t · x + i(a² sin 2t/4 - t/2))` solves
  `i ∂ₜψ = (p̂² + x̂²)/2 ψ`; its Wigner function `π⁻¹ exp(-(x - a cos t)² - (p + a sin t)²)`
  rotates rigidly in phase space, following the classical orbit, and is not stationary for
  `a ≠ 0`;
* the free Gaussian packet `ψ_t(x) = π^{-1/4} (1 + it)^{-1/2} exp(-x²/(2(1 + it)))` solves
  `i ∂ₜψ = p̂²/2 ψ`; its Wigner function `π⁻¹ exp(-(x - pt)² - p²)` is transported along free
  classical trajectories, `W_t(x,p) = W_0(x - pt, p)`;
* the first excited oscillator state `x e^{-x²/2}` has eigenvalue `3/2`, and its Wigner function is
  negative at the origin.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `Ĥ` is `schrodingerHam 1 1 V` with
`V = x²/2` or `V = 0`; differentiability of the paths is in the Schwartz topology, as required by
`moyal_evolution_wigner`; `(1 + it)^{-1/2}` is the principal branch. The excited state is not
normalised.

Results.
* `exists_coherent_path`, `coherent_solves_schrodinger`: the coherent state is a path in
  `𝓢(ℝ, ℂ)`, differentiable in the Schwartz topology, solving the Schrödinger equation.
* `wigner_coherent`, `wigner_coherent_rotation`: the closed-form Wigner function and its rigid
  rotation `W_t(x,p) = W_0(x cos t - p sin t, x sin t + p cos t)`.
* `wigner_coherent_hasDerivAt`, `wigner_coherent_not_stationary`: `∂ₜW` in closed form, and
  `∂ₜW = -2a e⁻¹/π ≠ 0` at one phase-space point when `a ≠ 0`.
* `wigner_coherent_moyal`: the Moyal evolution theorem on this path gives `∂ₜW = -p ∂ₓW + x ∂ₚW`.
* `exists_free_path`, `free_solves_schrodinger`, `wigner_free`, `wigner_free_transport`,
  `wigner_free_moyal`: the same for the free packet, with `∂ₜW = -p ∂ₓW`.
* `exists_schwartz_excited`, `schrodingerHam_excited`, `wigner_excited_origin_neg`,
  `wigner_excited_moyal_stationary`: the first excited state, `W(0,0) < 0`, and its vanishing
  Moyal bracket.

Proof sketch. Both paths are written as `λ(t) e^{-α(t)x² + w(t)x}` (`α = 1/2`, `w = a e^{-it}` for
the coherent state; `α = 1/(2(1 + it))`, `w = 0` for the free packet), so `gaussian_path_hasDeriv`
gives Schwartz-topology differentiability; the Schrödinger equation is checked pointwise from
`(e^{-αx² + wx})'' = ((w - 2αx)² - 2α) e^{-αx² + wx}`, using `w' = -iw` and `α' = -2iα²`. The
coherent-state correlation is that of the ground state shifted by `a cos t` and modulated by
`a sin t`, so `wigner_gaussian` gives its Wigner function. For the free packet the correlation is a
complex Gaussian in `y`, and Mathlib's Gaussian Fourier integral gives the closed form; the prefactor
`|(1 + it)^{-1/2}|² = (1 + t²)^{-1/2}` cancels. At the origin the excited-state integrand is
`-(y²/4) e^{-y²/4}`, whose integral is negative.

Not covered: coherent states of general frequency, mass or `ħ`, squeezed states, higher excited
states, and existence of Schrödinger dynamics for general initial data.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### The coherent state -/

/-- The harmonic-oscillator coherent state with `ħ = m = ω = 1`:
`ψ_t(x) = π^{-1/4} exp(-(x - a cos t)²/2 - i a sin t · x + i(a² sin 2t/4 - t/2))`. -/
noncomputable def coherentWave (a t x : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (-(((x - a * Real.cos t) ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((a * Real.sin t * x : ℝ) : ℂ) +
      Complex.I * ((a ^ 2 * Real.sin (2 * t) / 4 - t / 2 : ℝ) : ℂ))

/-- **The coherent state is a path of Schwartz functions.** -/
theorem exists_coherent_path (a : ℝ) :
    ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = coherentWave a t x := by
  sorry

/-- **The coherent state solves the Schrödinger equation.** For `ħ = m = 1` and `V = x²/2`, the
coherent state is differentiable in the Schwartz topology at every `t`, and its derivative `ψ'`
satisfies `i ψ' = Ĥ ψ_t`. -/
theorem coherent_solves_schrodinger (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' = schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) (ψ t) := by
  sorry

/-- **Wigner function of the coherent state.** With `ħ = 1`,
`W_t(x,p) = π⁻¹ exp(-(x - a cos t)² - (p + a sin t)²)`: a Gaussian centred on the classical
trajectory `(a cos t, -a sin t)`. -/
theorem wigner_coherent (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = coherentWave a t x)
    (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      ((Real.exp (-(x - a * Real.cos t) ^ 2 - (p + a * Real.sin t) ^ 2) / Real.pi : ℝ) : ℂ) := by
  sorry

/-- **Rigid rotation in phase space.** The coherent-state Wigner function at time `t` is the one at
time `0` rotated by the angle `t`: `W_t(x,p) = W_0(x cos t - p sin t, x sin t + p cos t)`. -/
theorem wigner_coherent_rotation (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p =
      wigner 1 (ψ 0) (x * Real.cos t - p * Real.sin t) (x * Real.sin t + p * Real.cos t) := by
  sorry

/-- The closed-form time derivative of the coherent-state Wigner function. -/
theorem wigner_coherent_hasDerivAt (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      ((Real.exp (-(x - a * Real.cos t) ^ 2 - (p + a * Real.sin t) ^ 2) / Real.pi *
        (-2 * a * ((x - a * Real.cos t) * Real.sin t + (p + a * Real.sin t) * Real.cos t)) :
          ℝ) : ℂ) t := by
  sorry

/-- **The coherent state is not stationary.** For `a ≠ 0` the Wigner function moves: at the
phase-space point `(a cos t + sin t, cos t - a sin t)` its time derivative is `-2a e⁻¹/π ≠ 0`. -/
theorem wigner_coherent_not_stationary (a : ℝ) (ha : a ≠ 0) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t : ℝ) :
    deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t) (Real.cos t - a * Real.sin t)) t =
        ((-2 * a * Real.exp (-1) / Real.pi : ℝ) : ℂ) ∧
      deriv (fun s => wigner 1 (ψ s) (a * Real.cos t + Real.sin t)
        (Real.cos t - a * Real.sin t)) t ≠ 0 := by
  sorry

/-- **Moyal evolution of the coherent state is classical Liouville flow.** Instantiating the Moyal
evolution equation on the coherent-state path (`ħ = m = 1`, `V = x²/2`) gives
`∂ₜW = -p ∂ₓW + x ∂ₚW`: for a quadratic potential the Moyal bracket is the Poisson bracket. -/
theorem wigner_coherent_moyal (a : ℝ) (ψ : ℝ → 𝓢(ℝ, ℂ))
    (hψ : ∀ t x, ψ t x = coherentWave a t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 (ψ t) x p') p) t := by
  sorry

/-! ### The free Gaussian wave packet -/

/-- The free Gaussian packet with `ħ = m = 1` and initial state `π^{-1/4} e^{-x²/2}`:
`ψ_t(x) = π^{-1/4} (1 + it)^{-1/2} exp(-x²/(2(1 + it)))` (principal branch). -/
noncomputable def freeWave (t x : ℝ) : ℂ :=
  ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (1 + Complex.I * t) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-(x : ℂ) ^ 2 / (2 * (1 + Complex.I * t)))

/-- **The free packet is a path of Schwartz functions.** -/
theorem exists_free_path : ∃ ψ : ℝ → 𝓢(ℝ, ℂ), ∀ t x, ψ t x = freeWave t x := by
  sorry

/-- **The free packet solves the free Schrödinger equation.** For `ħ = m = 1` and `V = 0`, the
packet is differentiable in the Schwartz topology and `i ψ' = Ĥ ψ_t = -ψ_t''/2`. -/
theorem free_solves_schrodinger (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t : ℝ) :
    ∃ ψ' : 𝓢(ℝ, ℂ), Tendsto (fun s => (s - t)⁻¹ • (ψ s - ψ t)) (𝓝[≠] t) (𝓝 ψ') ∧
      (Complex.I * ((1 : ℝ) : ℂ)) • ψ' = schrodingerHam 1 1 0 (ψ t) := by
  sorry

/-- **Wigner function of the free packet.** With `ħ = 1`,
`W_t(x,p) = π⁻¹ exp(-(x - pt)² - p²)`. -/
theorem wigner_free (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    wigner 1 (ψ t) x p = ((Real.exp (-(x - p * t) ^ 2 - p ^ 2) / Real.pi : ℝ) : ℂ) := by
  sorry

/-- **Free transport of the Wigner function.** The free-packet Wigner function is transported
along straight classical trajectories: `W_t(x,p) = W_0(x - pt, p)`. -/
theorem wigner_free_transport (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x)
    (t x p : ℝ) : wigner 1 (ψ t) x p = wigner 1 (ψ 0) (x - p * t) p := by
  sorry

/-- **Moyal evolution of the free packet.** Instantiating the Moyal evolution equation on the free
packet (`ħ = m = 1`, `V = 0`) gives the free Liouville equation `∂ₜW = -p ∂ₓW`. -/
theorem wigner_free_moyal (ψ : ℝ → 𝓢(ℝ, ℂ)) (hψ : ∀ t x, ψ t x = freeWave t x) (t x p : ℝ) :
    HasDerivAt (fun s => wigner 1 (ψ s) x p)
      (-(p : ℂ) * deriv (fun x' => wigner 1 (ψ t) x' p) x) t := by
  sorry

/-! ### The first excited oscillator state -/

/-- **The first excited state is a Schwartz function.** -/
theorem exists_schwartz_excited :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
  sorry

/-- **First excited oscillator state.** With `ħ = m = 1` and `V = x²/2`, `x e^{-x²/2}` is an
eigenfunction of `Ĥ` with eigenvalue `3/2`. -/
theorem schrodingerHam_excited (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (3 / 2 : ℂ) • φ := by
  sorry

/-- **Negativity of the excited-state Wigner function.** For `φ(x) = x e^{-x²/2}` and `ħ = 1`,
`W(0,0)` is real and negative, so the Wigner function is not a probability density
(the standard non-classicality witness). -/
theorem wigner_excited_origin_neg (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    (wigner 1 φ 0 0).re < 0 ∧ (wigner 1 φ 0 0).im = 0 := by
  sorry

/-- **Moyal stationarity of the first excited state.** `-p ∂ₓW + x ∂ₚW = 0` for
`φ(x) = x e^{-x²/2}`, `ħ = m = 1`, `V = x²/2`. -/
theorem wigner_excited_moyal_stationary (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    -(p : ℂ) * deriv (fun x' => wigner 1 φ x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 φ x p') p = 0 := by
  sorry

end Coelestis.QuantumDynamics
