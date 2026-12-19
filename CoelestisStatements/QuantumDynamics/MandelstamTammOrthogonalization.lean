import CoelestisStatements.QuantumDynamics.MandelstamTammBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# QD-03 · Mandelstam–Tamm orthogonalization time for finite-dimensional Schrödinger evolution

Theory: the Mandelstam–Tamm quantum speed limit (catalogue parent QD-03) in its
orthogonalization-time form: a state that evolves into an orthogonal state needs at least the
time `t ≥ πℏ/(2ΔE)`.

Setting and assumptions: a finite-dimensional complex inner-product space `V`, a fixed
Hermitian (symmetric) Hamiltonian `H`, a constant `ℏ > 0` and a trajectory `ψ : ℝ → V` that
satisfies the Schrödinger equation `ψ' = -(i/ℏ) H ψ` at every time, with a normalized initial
state `‖ψ 0‖ = 1`. The energy spread is `ΔE = quantumStdDev H (ψ 0) = ‖Hψ₀ - ⟨H⟩ψ₀‖`, the
convention of QD-30 (it equals `√(⟨H²⟩ - ⟨H⟩²)` for a unit vector, `quantumStdDev_sq`).
Positivity of `ΔE` is not assumed: it is part of the conclusion, since an energy eigenstate
never becomes orthogonal to itself. The bound is stated for `|t|`, so it covers evolution
forwards and backwards in time.

Version: pure states, time-independent Hamiltonian, the Mandelstam–Tamm (not the
Margolus–Levitin) bound. The intermediate results are the survival-probability speed bound
`|dp/dt| ≤ 2 (ΔE/ℏ) √p √(1-p)` for `p(t) = |⟨ψ₀|ψ(t)⟩|²` and the fidelity-angle bound
`arccos |⟨ψ₀|ψ(t)⟩| ≤ ΔE |t| / ℏ`.

Proof sketch: the norm is conserved. Writing `Hψ₀ = ⟨H⟩ψ₀ + v₀` with `v₀ ⟂ ψ₀` and
`‖v₀‖ = ΔE`, the amplitude `c(t) = ⟨ψ₀|ψ(t)⟩` satisfies `c' = -(i/ℏ)(⟨H⟩c + ⟨v₀|ψ(t) - cψ₀⟩)`;
Cauchy–Schwarz gives the survival-probability bound. For `0 < k < 1` the function
`arccos (k (2p - 1))` is differentiable with derivative bounded by `2ΔE/ℏ`, so by the mean value
theorem it is `2ΔE/ℏ`-Lipschitz; letting `k → 1` gives `arccos (2p - 1) ≤ 2ΔE|t|/ℏ`, and
`arccos (2r² - 1) = 2 arccos r`. Orthogonality `c(t) = 0` gives `π/2 ≤ ΔE|t|/ℏ`. The regularization
by `k` avoids the endpoints `p ∈ {0, 1}`, where `arccos √p` is not differentiable.

Not covered: the Margolus–Levitin bound `t ≥ πℏ/(2(⟨H⟩ - E₀))`; mixed states;
time-dependent, infinite-dimensional or unbounded Hamiltonians.

Catalogue id: QD-03 (remaining gap; extension after QD-30). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open scoped InnerProductSpace ComplexConjugate

/-- Survival-probability speed bound: along a Schrödinger trajectory with Hermitian `H` and
normalized initial state, `p(s) = |⟨ψ 0|ψ s⟩|²` is differentiable and
`|dp/ds| ≤ 2 (ΔE/ℏ) √p √(1-p)`, written with `r = |⟨ψ 0|ψ s⟩|` as `2 (ΔE/ℏ) r √(1 - r²)`. -/
theorem survival_probability_speed_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    (s : ℝ) :
    HasDerivAt (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) (deriv (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) s) s ∧
      |deriv (fun u => ‖⟪ψ 0, ψ u⟫_ℂ‖ ^ 2) s| ≤
        2 * (quantumStdDev H (ψ 0) / ℏ) * ‖⟪ψ 0, ψ s⟫_ℂ‖ *
          Real.sqrt (1 - ‖⟪ψ 0, ψ s⟫_ℂ‖ ^ 2) := by
  sorry

/-- Fidelity-angle form of the Mandelstam–Tamm bound: along a Schrödinger trajectory with
Hermitian `H` and normalized initial state, the angle between the initial and the evolved state
grows at most at the rate `ΔE/ℏ`: `arccos |⟨ψ 0|ψ t⟩| ≤ ΔE |t| / ℏ`. -/
theorem mandelstam_tamm_angle_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    (t : ℝ) :
    Real.arccos ‖⟪ψ 0, ψ t⟫_ℂ‖ ≤ quantumStdDev H (ψ 0) * |t| / ℏ := by
  sorry

/-- Mandelstam–Tamm orthogonalization time: along a Schrödinger trajectory `iℏ ψ' = Hψ` of a
finite-dimensional system with Hermitian Hamiltonian `H` and normalized initial state, if the
evolved state `ψ t` is orthogonal to the initial state then the energy spread
`ΔE = quantumStdDev H (ψ 0)` is positive and `|t| ≥ πℏ/(2ΔE)`. -/
theorem mandelstam_tamm_orthogonalization_time {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (H : V →L[ℂ] V)
    (hH : H.toLinearMap.IsSymmetric) {ℏ : ℝ} (hℏ : 0 < ℏ) {ψ : ℝ → V}
    (hψ : ∀ s, HasDerivAt ψ (-((Complex.I / (ℏ : ℂ)) • H (ψ s))) s) (hNorm : ‖ψ 0‖ = 1)
    {t : ℝ} (hOrth : ⟪ψ 0, ψ t⟫_ℂ = 0) :
    0 < quantumStdDev H (ψ 0) ∧
      Real.pi * ℏ / (2 * quantumStdDev H (ψ 0)) ≤ |t| := by
  sorry

end Coelestis.QuantumDynamics
