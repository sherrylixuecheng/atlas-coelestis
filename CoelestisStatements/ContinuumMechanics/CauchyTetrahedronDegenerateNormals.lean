import CoelestisStatements.ContinuumMechanics.CauchyTetrahedronLimitAssembly
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# FL-04 · Continuous extension to degenerate tetrahedral normals

The inclined-face tetrahedron gives a local force identity for unit normals with
all coordinate components nonzero. For traction continuous on the unit sphere,
normalized perturbations of any unit normal yield the force identity at normals
with vanishing components. Coordinate action and reaction make the weighted
coordinate tractions linear in the normal components, so they converge as well.
The full force identity and the zero local couple then give a unique symmetric
Cauchy stress. The force identity for nondegenerate tetrahedra, coordinate action
and reaction, and the local couple identity are premises.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.ContinuumMechanics

/-- A continuous traction satisfying local force balance for nondegenerate
tetrahedra admits a unique symmetric stress when the coordinate tractions
obey action and reaction and have zero local couple. -/
theorem cauchy_stress_of_nondegenerate_tetrahedral_balance (T : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hContinuous : ContinuousOn T {n | (∑ i, n i ^ 2) = 1})
    (hOpposite : ∀ i, T (-cauchyAxis i) = -T (cauchyAxis i))
    (hForce : ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → (∀ i, n i ≠ 0) →
      T n + ∑ i, |n i| • T (if 0 ≤ n i then -cauchyAxis i else cauchyAxis i) = 0)
    (hTorque : cauchyTractionCouple T = 0) :
    ∃! σ : Matrix (Fin 3) (Fin 3) ℝ,
      σ.transpose = σ ∧ ∀ n : Fin 3 → ℝ, (∑ i, n i ^ 2) = 1 → σ.mulVec n = T n := by
  sorry

end Coelestis.ContinuumMechanics
