import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AM-41 · Finite-lattice Gross–Pitaevskii ground-state density

On a nonempty finite lattice, the density is nonnegative with total mass one. For real
nonnegative site amplitudes it is the square of the amplitude. The kinetic hopping has
nonnegative weights and contributes minus the weighted products of amplitudes. The diagonal
kinetic energy is included in the site potential. Repulsive onsite interactions give a positive
coefficient of the squared density.

The compact simplex gives existence. The midpoint inequality for the geometric mean makes
the hopping term convex, and the onsite interaction makes the full energy strictly midpoint
convex. Together these give a unique ground-state density and hence a unique nonnegative
amplitude. This finite-lattice result leaves the continuum harmonic-trap problem (AM-27),
strict positivity, phase characterization and the stationary equation open.
-/

namespace Coelestis.AMOPhysics

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Densities of total mass one on the lattice. -/
def gpDensities (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {ρ | (∀ i, 0 ≤ ρ i) ∧ ∑ i, ρ i = 1}

/-- Discrete Gross–Pitaevskii energy on nonnegative amplitudes expressed in the density. -/
noncomputable def gpLatticeEnergy (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (ρ : ι → ℝ) : ℝ :=
  (∑ i, (V i * ρ i + g * ρ i ^ 2)) -
    ∑ i, ∑ j, w i j * (√(ρ i) * √(ρ j))

/-- For nonnegative hopping and repulsive onsite coupling the finite GP energy has exactly
one minimizer on the normalized density simplex. -/
theorem gp_lattice_unique_ground_density [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (hw : ∀ i j, 0 ≤ w i j) (hg : 0 < g) :
    ∃! ρ, ρ ∈ gpDensities ι ∧ IsMinOn (gpLatticeEnergy V w g) (gpDensities ι) ρ := by
  sorry

end Coelestis.AMOPhysics
