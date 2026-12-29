import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicDecay
import CoelestisStatements.ContinuumMechanics.RayleighBenardPeriodicThreshold

/-!
# Sharp periodic linear Rayleigh–Bénard stability (FL-71)

In the classical, horizontally separated free-free problem, the discrete
neutral threshold gives exponential vertical energy decay at every allowed
positive horizontal wavenumber below threshold. At and above threshold a
minimizing wavenumber has a real time-dependent fundamental sine solution
with positive initial vertical energy. Its energy is constant at threshold
and strictly increasing above it.

The equivalence concerns decay of each positive horizontal mode individually.
It does not require or assert a rate uniform over the horizontal lattice.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ContinuumMechanics

/-- Classical separated evolution for the vertical velocity and temperature
on the unit plate interval. The endpoint conditions encode free isothermal plates. -/
structure RayleighBenardClassicalEvolution (k Pr Ra : ℝ)
    (w θ wDot θDot : ℝ → ℝ → ℝ) : Prop where
  velocity_smooth : ∀ t, ContDiff ℝ 2 (w t)
  laplacian_smooth : ∀ t, ContDiff ℝ 2 (rayleighBenardVertical k (w t))
  temperature_smooth : ∀ t, ContDiff ℝ 2 (θ t)
  velocity_lower : ∀ t, w t 0 = 0
  velocity_upper : ∀ t, w t 1 = 0
  laplacian_lower : ∀ t, rayleighBenardVertical k (w t) 0 = 0
  laplacian_upper : ∀ t, rayleighBenardVertical k (w t) 1 = 0
  temperature_lower : ∀ t, θ t 0 = 0
  temperature_upper : ∀ t, θ t 1 = 0
  laplacian_continuous : Continuous (fun p : ℝ × ℝ => rayleighBenardVertical k (w p.1) p.2)
  temperature_continuous : Continuous (fun p : ℝ × ℝ => θ p.1 p.2)
  laplacian_rate_continuous : ContinuousOn (fun p : ℝ × ℝ => wDot p.1 p.2) (Ioi 0 ×ˢ univ)
  temperature_rate_continuous : ContinuousOn (fun p : ℝ × ℝ => θDot p.1 p.2) (Ioi 0 ×ˢ univ)
  laplacian_rate : ∀ t > 0, ∀ z,
    HasDerivAt (fun s => rayleighBenardVertical k (w s) z) (wDot t z) t
  temperature_rate : ∀ t > 0, ∀ z, HasDerivAt (fun s => θ s z) (θDot t z) t
  momentum : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, wDot t z =
    Pr * rayleighBenardVertical k (rayleighBenardVertical k (w t)) z - Pr * Ra * k ^ 2 * θ t z
  heat : ∀ t > 0, ∀ z ∈ Icc (0 : ℝ) 1, θDot t z = rayleighBenardVertical k (θ t) z + w t z

/-- Sum of the squared vertical L² norms of velocity and temperature. -/
noncomputable def rayleighBenardVerticalEnergy (w θ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, (w t z ^ 2 + θ t z ^ 2)

/-- Below the exact periodic threshold, each allowed mode decays exponentially. -/
theorem rayleigh_periodic_classical_decay (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr)
    (hRa : Ra < rayleighPeriodicThreshold step) (j : ℕ) (hj : 0 < j)
    (w θ wDot θDot : ℝ → ℝ → ℝ)
    (hEvolution : RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot) :
    ∃ K > 0, ∃ c > 0, ∀ t ≥ 0, rayleighBenardVerticalEnergy w θ t ≤
      K * rayleighBenardVerticalEnergy w θ 0 * Real.exp (-c * t) := by
  sorry

/-- At and above the threshold a minimizing mode has a real classical trajectory
with positive energy and exponent zero exactly at equality. -/
theorem rayleigh_periodic_classical_nondecay (step Pr Ra : ℝ) (hStep : 0 < step) (hPr : 0 < Pr)
    (hRa : rayleighPeriodicThreshold step ≤ Ra) :
    ∃ j : ℕ, 0 < j ∧ rayleighPeriodicFundamental ((j : ℝ) * step) = rayleighPeriodicThreshold step ∧
      ∃ (σ : ℝ) (w θ wDot θDot : ℝ → ℝ → ℝ), 0 ≤ σ ∧
        (σ = 0 ↔ Ra = rayleighPeriodicThreshold step) ∧
        RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot ∧
        0 < rayleighBenardVerticalEnergy w θ 0 ∧
        ∀ t : ℝ, rayleighBenardVerticalEnergy w θ t =
          rayleighBenardVerticalEnergy w θ 0 * Real.exp (2 * σ * t) := by
  sorry

/-- The exact threshold separates universal fixed-mode exponential decay
from the existence of a classical nondecaying trajectory. -/
theorem rayleigh_periodic_classical_stability_iff (step Pr Ra : ℝ) (hStep : 0 < step)
    (hPr : 0 < Pr) :
    Ra < rayleighPeriodicThreshold step ↔
      ∀ j : ℕ, 0 < j → ∀ w θ wDot θDot : ℝ → ℝ → ℝ,
        RayleighBenardClassicalEvolution ((j : ℝ) * step) Pr Ra w θ wDot θDot →
        ∃ K > 0, ∃ c > 0, ∀ t ≥ 0, rayleighBenardVerticalEnergy w θ t ≤
          K * rayleighBenardVerticalEnergy w θ 0 * Real.exp (-c * t) := by
  sorry

end Coelestis.ContinuumMechanics
