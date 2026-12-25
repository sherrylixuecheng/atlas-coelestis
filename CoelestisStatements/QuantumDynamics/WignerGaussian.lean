import CoelestisStatements.QuantumDynamics.WignerWeyl

/-!
# Stationary states, the oscillator ground state and its Wigner function (QD-13)

Theory. An eigenfunction `Ĥ φ = E φ` of the Schrödinger operator gives the stationary solution
`ψ_t = e^{-iEt/ħ} φ`; its Wigner function does not change in time, so by the Moyal evolution
equation the Moyal bracket `{H, W_φ}_M` vanishes. The harmonic-oscillator ground state
`φ(x) = e^{-x²/2}` (with `ħ = m = 1`, `V = x²/2`, `E = 1/2`) is the standard example: its Wigner
function is the phase-space Gaussian `e^{-x²-p²}/√π`, and stationarity reads `-p ∂ₓW + x ∂ₚW = 0`.

Version (one degree of freedom). States in `𝓢(ℝ, ℂ)`; `Ĥ = p̂²/2m + V(x̂)` is `schrodingerHam`
with `V` a real polynomial; differentiability of paths is in the Schwartz topology, as in
`moyal_evolution_wigner`. The Gaussian is not normalised (`‖φ‖² = √π`).

Results.
* `exists_schwartz_gaussian`: `x ↦ e^{-x²/2}` is a Schwartz function.
* `schrodingerHam_gaussian`: `Ĥ φ = φ/2` for `ħ = m = 1`, `V = x²/2`.
* `wigner_smul`: `W_{cψ} = |c|² W_ψ`.
* `stationary_solves_schrodinger`: if `Ĥ φ = E φ` then `e^{-iEt/ħ} φ` is Schwartz-differentiable
  and solves `iħ ∂ₜψ = Ĥ ψ`, i.e. it satisfies the hypotheses of `moyal_evolution_wigner`.
* `moyal_bracket_eq_zero_of_eigen`: the right-hand side of the Moyal equation vanishes at `W_φ`
  for every eigenfunction `φ`.
* `wigner_gaussian`: `W(x,p) = e^{-x²-p²}/√π` for `φ = e^{-x²/2}`, `ħ = 1`.
* `wigner_gaussian_moyal_stationary`: `-p ∂ₓW + x ∂ₚW = 0` for the oscillator ground state,
  obtained from the Moyal evolution equation.

Proof sketch. Derivatives of `e^{-x²/2}` are polynomials times `e^{-x²/2}`, and
`|x|ⁿ e^{-x²/2} ≤ 2ⁿ n!` from the exponential series, which gives the Schwartz seminorm bounds.
`φ'' = (x² - 1) φ` gives the eigen-equation. The stationary path is differentiable because the
phase `e^{-iEt/ħ}` is, and `t ↦ c(t) • φ` is continuous linear in `c`. The Wigner function of the
stationary path is constant (`|e^{-iEt/ħ}| = 1`), so uniqueness of derivatives turns the Moyal
evolution equation into the vanishing bracket. For the Gaussian, the correlation is
`e^{-x²} e^{-y²/4}` and Mathlib's Gaussian Fourier integral gives `2√π e^{-p²}`. For `V = x²/2`
only `V' = x` survives in the bracket.

Not covered: excited oscillator states, time-dependent (non-stationary) solutions, and existence
of Schrödinger dynamics for general initial data.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Filter Topology Polynomial

/-! ### The Gaussian as a Schwartz function -/

/-- **The Gaussian is a Schwartz function.** -/
theorem exists_schwartz_gaussian :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
  sorry

/-! ### Harmonic-oscillator ground state -/

/-- **Harmonic-oscillator ground state.** With `ħ = m = 1` and `V(x) = x²/2`, the Gaussian
`e^{-x²/2}` is an eigenfunction of `Ĥ = p̂²/2 + V(x̂)` with eigenvalue `1/2`. -/
theorem schrodingerHam_gaussian (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) :
    schrodingerHam 1 1 (C (1 / 2 : ℝ) * X ^ 2) φ = (1 / 2 : ℂ) • φ := by
  sorry

/-! ### Stationary states -/

/-- `W_{cψ} = |c|² W_ψ`. -/
theorem wigner_smul (ħ : ℝ) (c : ℂ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (c • ψ) x p = ((‖c‖ ^ 2 : ℝ) : ℂ) * wigner ħ ψ x p := by
  sorry

/-- **Stationary states solve the Schrödinger equation.** If `Ĥ φ = E φ` with `E` real and
`ħ ≠ 0`, then `ψ_t = e^{-iEt/ħ} φ` is differentiable in the Schwartz topology with derivative
`-(iE/ħ) ψ_t`, and `iħ ∂ₜψ = Ĥ ψ`. -/
theorem stationary_solves_schrodinger (ħ m : ℝ) (hħ : ħ ≠ 0) (V : Polynomial ℝ) (E : ℝ)
    (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (t : ℝ) :
    Tendsto (fun s => (s - t)⁻¹ • (Complex.exp (-(Complex.I * ((E * s / ħ : ℝ) : ℂ))) • φ -
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ)) (𝓝[≠] t)
      (𝓝 ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ)) ∧
    (Complex.I * ħ) • ((-(Complex.I * ((E / ħ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ)))) • φ) =
      schrodingerHam ħ m V (Complex.exp (-(Complex.I * ((E * t / ħ : ℝ) : ℂ))) • φ) := by
  sorry

/-- **Stationary Wigner functions have vanishing Moyal bracket.** If `Ĥ φ = E φ` with `E` real, the
right-hand side of the Moyal evolution equation vanishes at `W_φ`:
`-(p/m) ∂ₓW + ∑ₖ odd V⁽ᵏ⁾(x)/k! (ħ/2i)^(k-1) ∂ₚᵏW = 0`. -/
theorem moyal_bracket_eq_zero_of_eigen (ħ m : ℝ) (hħ : 0 < ħ) (hm : m ≠ 0) (V : Polynomial ℝ)
    (E : ℝ) (φ : 𝓢(ℝ, ℂ)) (hEig : schrodingerHam ħ m V φ = (E : ℂ) • φ) (x p : ℝ) :
    -((p / m : ℝ) : ℂ) * deriv (fun x' => wigner ħ φ x' p) x +
        ∑ j ∈ Finset.range (V.natDegree + 1),
          (((hasseDeriv (2 * j + 1) V).eval x * (-(ħ ^ 2 / 4)) ^ j : ℝ) : ℂ) *
            iteratedDeriv (2 * j + 1) (fun p' => wigner ħ φ x p') p = 0 := by
  sorry

/-! ### The Wigner function of the Gaussian -/

/-- **Wigner function of the oscillator ground state.** For `φ(x) = e^{-x²/2}` and `ħ = 1`,
`W(x,p) = e^{-x²-p²}/√π` (the normalised state `π^{-1/4} φ` has `W = e^{-x²-p²}/π`). -/
theorem wigner_gaussian (φ : 𝓢(ℝ, ℂ)) (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 φ x p = ((Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  sorry

/-- **Moyal stationarity of the oscillator ground state.** For `φ(x) = e^{-x²/2}`, `ħ = m = 1` and
`V = x²/2`, the Moyal evolution equation applied to the stationary path `e^{-it/2} φ` gives
`-p ∂ₓW + x ∂ₚW = 0` (the Moyal bracket of `H = (p² + x²)/2` reduces to its Poisson bracket). -/
theorem wigner_gaussian_moyal_stationary (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    -(p : ℂ) * deriv (fun x' => wigner 1 φ x' p) x +
        (x : ℂ) * deriv (fun p' => wigner 1 φ x p') p = 0 := by
  sorry

end Coelestis.QuantumDynamics
