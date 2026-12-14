import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# NE-07 · Ornstein–Uhlenbeck process (statement)

**Theory.** The Ornstein–Uhlenbeck process `dx = −γ x dt + √(2D) dW` (with real diffusion strength
`D ≥ 0`) describes, for example, the velocity of a Brownian particle under Stokes friction `γ` and
thermal noise of strength `D`. Its first two moments obey closed linear equations

* mean: `dm/dt = −γ m`,
* variance: `dΣ/dt = −2γ Σ + 2D`.

From these: the mean relaxes as `m(t) = m(0) e^{−γt} → 0`; the variance relaxes as
`Σ(t) = D/γ + (Σ(0) − D/γ) e^{−2γt} → D/γ`, and `D/γ` is the only stationary variance. In the
stationary state the autocorrelation `C(t) = ⟨x(s+t) x(s)⟩` obeys the same equation as the mean
for `t ≥ 0` (regression of fluctuations: `E[x(s+t) | x(s)] = x(s) e^{−γt}`), starts at the
stationary variance `C(0) = D/γ`, and is even in `t` by time-translation invariance; hence
`C(t) = (D/γ) e^{−γ|t|}`. The stationary law is the centred Gaussian
`p(x) = exp(−γx²/(2D)) / √(2πD/γ)`: it has zero probability flux `γ x p + D p' = 0`, so it
solves the stationary Fokker–Planck equation `∂ₓ(γ x p) + D ∂ₓ² p = 0`, has mass one, mean zero and
variance `D/γ`. For a particle velocity with `D = γ k_B T / M` this is the Maxwell variance
`k_B T / M`.

**Setting.** Real parameters and `γ > 0` (friction rate). The real SDE requires `D ≥ 0`; the moment
ODE theorems are algebraic and intentionally hold for arbitrary real `D`. Where the Gaussian density
appears, `D > 0` is required. The moment equations are taken as the stated model: they are explicit
hypotheses on arbitrary real functions `m`, `Σ`, `C` of time, holding on the half-line `t ≥ 0` (the derivative
at `t = 0` is one-sided). The autocorrelation hypotheses (`C` even, `C(0) = D/γ`, regression
equation on `t ≥ 0`) are the stationarity assumptions in explicit form.

**Not covered here.** Stochastic calculus: the existence of the process, the Itô derivation of the
moment equations from the SDE or of the regression property, Gaussianity of the transition law at
finite times, the Fokker–Planck equation for time-dependent densities and convergence of densities
to the stationary one, the Ornstein–Uhlenbeck position process and its mean-square displacement,
several dimensions, and the general Fokker–Planck stationary Gibbs density (NE-03).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/OrnsteinUhlenbeck.lean` under the same names.
-/

namespace Coelestis.Nonequilibrium

open Real Filter Topology Set MeasureTheory

/-- **Mean relaxation.** A solution of the mean equation `dm/dt = −γ m` on `t ≥ 0` is
`m(t) = m(0) e^{−γt}`. -/
theorem ou_mean_eq {γ : ℝ} {m : ℝ → ℝ}
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    ∀ t, 0 ≤ t → m t = m 0 * Real.exp (-γ * t) := by
  sorry

/-- The mean decays to zero for `γ > 0`. -/
theorem ou_mean_tendsto {γ : ℝ} {m : ℝ → ℝ} (hγ : 0 < γ)
    (hMean : ∀ t, 0 ≤ t → HasDerivWithinAt m (-γ * m t) (Ici 0) t) :
    Tendsto m atTop (𝓝 0) := by
  sorry

/-- **Variance relaxation.** A solution of `dΣ/dt = −2γ Σ + 2D` on `t ≥ 0` is
`Σ(t) = D/γ + (Σ(0) − D/γ) e^{−2γt}`. -/
theorem ou_variance_eq {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    ∀ t, 0 ≤ t → S t = D / γ + (S 0 - D / γ) * Real.exp (-2 * γ * t) := by
  sorry

/-- **Unique stationary variance.** A solution of the variance equation is constant in time
exactly when it starts at `D/γ`. -/
theorem ou_variance_stationary_iff {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    (∀ t, 0 ≤ t → S t = S 0) ↔ S 0 = D / γ := by
  sorry

/-- **Approach to the stationary variance.** Every solution tends to `D/γ`. -/
theorem ou_variance_tendsto {γ D : ℝ} {S : ℝ → ℝ} (hγ : 0 < γ)
    (hVar : ∀ t, 0 ≤ t → HasDerivWithinAt S (-2 * γ * S t + 2 * D) (Ici 0) t) :
    Tendsto S atTop (𝓝 (D / γ)) := by
  sorry

/-- **Stationary autocorrelation.** An even function `C` with `C(0) = D/γ` that obeys the
regression equation `dC/dt = −γ C` on `t ≥ 0` is `C(t) = (D/γ) e^{−γ|t|}`. -/
theorem ou_stationary_autocorrelation {γ D : ℝ} {C : ℝ → ℝ} (hγ : 0 < γ)
    (hEven : ∀ t, C (-t) = C t) (hC0 : C 0 = D / γ)
    (hReg : ∀ t, 0 ≤ t → HasDerivWithinAt C (-γ * C t) (Ici 0) t) :
    ∀ t, C t = D / γ * Real.exp (-γ * |t|) := by
  sorry

/-- The stationary Ornstein–Uhlenbeck density `p(x) = exp(−γx²/(2D)) / √(2πD/γ)`: the centred
Gaussian with variance `D/γ`. -/
noncomputable def ouStationaryDensity (γ D x : ℝ) : ℝ :=
  Real.exp (-γ * x ^ 2 / (2 * D)) / Real.sqrt (2 * π * D / γ)

/-- The stationary density is strictly positive. -/
theorem ouStationaryDensity_pos {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    0 < ouStationaryDensity γ D x := by
  sorry

/-- **Zero probability flux.** `γ x p(x) + D p'(x) = 0` at every `x`. -/
theorem ouStationaryDensity_zero_flux {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    γ * x * ouStationaryDensity γ D x + D * deriv (ouStationaryDensity γ D) x = 0 := by
  sorry

/-- **Stationary Fokker–Planck equation.** The density is `C²` and
`∂ₓ(γ x p) + D ∂ₓ² p = 0` at every `x`. -/
theorem ouStationaryDensity_fokkerPlanck {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) (x : ℝ) :
    ContDiff ℝ 2 (ouStationaryDensity γ D) ∧
      deriv (fun y => γ * y * ouStationaryDensity γ D y) x +
        D * deriv (deriv (ouStationaryDensity γ D)) x = 0 := by
  sorry

/-- The stationary density has total mass one. -/
theorem ouStationaryDensity_integral {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, ouStationaryDensity γ D x = 1 := by
  sorry

/-- The stationary law has mean zero. -/
theorem ouStationaryDensity_mean {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x * ouStationaryDensity γ D x = 0 := by
  sorry

/-- The stationary law has variance `D/γ`, the limit of every solution of the variance
equation. -/
theorem ouStationaryDensity_variance {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∫ x, x ^ 2 * ouStationaryDensity γ D x = D / γ := by
  sorry

end Coelestis.Nonequilibrium
