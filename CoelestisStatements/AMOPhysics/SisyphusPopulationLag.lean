import CoelestisStatements.AMOPhysics.SisyphusPhaseAverage
import Mathlib

/-!
# AM-24 · Population lag and mean force in the reduced rate model

The prescribed optical pumping rates are Γs(1 ± cos θ)/9.
Their sum is the inverse of the pumping time, and their difference
sets the local equilibrium polarization to cos θ. At velocity v,
the phase advances at rate 2kv. Solving the stationary transport
equation for the polarization and averaging the resulting force gives
the exact reduced-model mean force, including its low-velocity slope.
The rates and state-dependent optical potentials are inputs here.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

noncomputable def sisyphusStationaryPolarization (a θ : ℝ) : ℝ :=
  (Real.cos θ + a * Real.sin θ) / (1 + a ^ 2)

noncomputable def sisyphusPolarizedForce (ℏ k d s a θ : ℝ) : ℝ :=
  -(2 / 3) * ℏ * k * d * s * Real.sin θ * sisyphusStationaryPolarization a θ

theorem sisyphus_stationary_population_lag (a θ : ℝ) :
    HasDerivAt (sisyphusStationaryPolarization a)
      ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) θ ∧
    a * ((-Real.sin θ + a * Real.cos θ) / (1 + a ^ 2)) =
      Real.cos θ - sisyphusStationaryPolarization a θ ∧
    |sisyphusStationaryPolarization a θ| ≤ 1 := by
  sorry

theorem sisyphus_stationary_mean_force (ℏ k d s a : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, sisyphusPolarizedForce ℏ k d s a θ) / Real.pi =
      -(1 / 3) * ℏ * k * d * s * a / (1 + a ^ 2) := by
  sorry

theorem sisyphus_stationary_mean_force_slope (ℏ k d Γ s : ℝ)
    (hΓ : 0 < Γ) (hs : 0 < s) :
    HasDerivAt
      (fun v => (∫ θ in (0 : ℝ)..Real.pi,
        sisyphusPolarizedForce ℏ k d s (2 * k * v * sisyphusPumpingTime Γ s) θ) / Real.pi)
      (-sisyphusFriction ℏ k d Γ s) 0 := by
  sorry

end Coelestis.AMOPhysics
