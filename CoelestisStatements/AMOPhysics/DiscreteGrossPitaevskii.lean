import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A discrete Gross–Pitaevskii ground-state identity (AM-42)

The real lattice amplitudes have fixed squared mass. The site potential is arbitrary, the
hopping matrix is symmetric and nonnegative, and the on-site quartic interaction is repulsive.
A supplied strictly positive stationary state is a ground state: subtract its stationary equation
from the energy to write the excess as a weighted square of amplitude-ratio differences and
a square of the density differences. For strictly positive hopping between every pair of distinct
sites, the only real minimizers are the stationary state and its negative.

This finite lattice model leaves the continuum harmonic-trap problem AM-27 open.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Discrete Gross–Pitaevskii energy with real amplitudes. The hopping sum runs over ordered pairs. -/
noncomputable def discreteGPEnergy (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (u : ι → ℝ) : ℝ :=
  (∑ i, (V i * u i ^ 2 + g / 2 * u i ^ 4)) - ∑ i, ∑ j, w i j * u i * u j

/-- Exact energy excess relative to a positive stationary state at the same squared mass. -/
theorem discrete_gp_energy_gap (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i) (hu : ∀ i, 0 < u i)
    (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g v - discreteGPEnergy V w g u =
      (∑ i, ∑ j, w i j * (u i * u j) / 2 * (v i / u i - v j / u j) ^ 2) +
        ∑ i, g / 2 * (v i ^ 2 - u i ^ 2) ^ 2 := by
  sorry

/-- A positive stationary state minimizes the energy, with equality only up to overall sign. -/
theorem discrete_gp_minimizer (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i)
    (hw : ∀ i j, 0 ≤ w i j) (hHop : ∀ i j, i ≠ j → 0 < w i j)
    (hg : 0 < g) (hu : ∀ i, 0 < u i) (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
      (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  sorry

end Coelestis.AMOPhysics
