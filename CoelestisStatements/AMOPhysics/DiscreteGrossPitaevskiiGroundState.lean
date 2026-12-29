import Mathlib
import CoelestisStatements.AMOPhysics.DiscreteGrossPitaevskii

/-!
# AM-27 · Existence of the positive finite-lattice Gross–Pitaevskii ground state

Setting: a nonempty finite lattice `ι`, real amplitudes `u : ι → ℝ` of unit squared mass,
an arbitrary real site potential `V`, a symmetric nonnegative hopping matrix `w`, and the
energy `discreteGPEnergy` of AM-42 (on-site quartic term `g / 2 * u ^ 4`).

AM-42 starts from a *supplied* strictly positive stationary state (`hu`, `hStationary`) and
AM-59 promotes a *supplied* nonnegative stationary state to strict positivity. This module
removes the supplied state:

* `discrete_gp_sphere_min_stationary`: a minimizer of the energy on the unit sphere solves the
  stationary discrete GP equation with a Lagrange multiplier `μ` (first variation along the
  normalized curve `(u + t h) / ‖u + t h‖`).
* `discrete_gp_positive_ground_state_exists`: if the hopping graph is connected, a strictly
  positive normalized stationary minimizer exists (compactness of the sphere, `|v|` lowers the
  hopping energy, then AM-59). No sign of `g` is needed.
* `discrete_gp_ground_state_unique`: with positive hopping between every pair of distinct
  sites and repulsive `g > 0`, AM-42 then shows that every normalized real minimizer is this
  state or its negative.

Proof sketch of the first variation: for a sphere minimizer `u` and any direction `h`,
`F(t) = Q(u + t h) N(t) + q(u + t h) - E(u) N(t)^2 ≥ 0` for all `t`, where `Q` is the quadratic
part, `q` the quartic part and `N(t) = ∑ (u + t h)^2`; `F(0) = 0`, so `F'(0) = 0`.

Not covered: the continuum harmonic-trap problem of AM-27 (existence in `H¹(ℝ³)`, positivity,
uniqueness up to phase, regularity), complex amplitudes (uniqueness is up to a real sign only),
and the dilute many-body limit.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- A minimizer of the finite-lattice GP energy on the unit sphere solves the stationary
discrete GP equation with a real Lagrange multiplier. -/
theorem discrete_gp_sphere_min_stationary (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (u : ι → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hmin : IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u) :
    ∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i := by
  sorry

/-- On a connected finite lattice with symmetric nonnegative hopping, a strictly positive
normalized minimizer of the discrete GP energy exists and solves the stationary equation. -/
theorem discrete_gp_positive_ground_state_exists [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      IsMinOn (discreteGPEnergy V w g) {v : ι → ℝ | ∑ i, v i ^ 2 = 1} u ∧
      ∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i := by
  sorry

/-- With positive hopping between all distinct sites and repulsive on-site coupling, the
finite-lattice GP ground state exists, is strictly positive and stationary, and every
normalized real minimizer equals it up to an overall sign. -/
theorem discrete_gp_ground_state_unique [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hHop : ∀ i j, i ≠ j → 0 < w i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
        discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
          (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  sorry

end Coelestis.AMOPhysics
