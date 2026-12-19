import Mathlib

/-!
# QF-11 · Finite-volume charge obstruction to a nondegenerate vacuum

An operator commuting with the Hamiltonian preserves each energy
eigenspace. For Hermitian charge, a nonzero vacuum expectation of its
commutator with an order parameter implies that the vacuum eigenspace
contains a vector independent of the vacuum. This is a finite operator
obstruction. The thermodynamic limit, local current and relativistic
massless particle interpretation remain outside the result.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

/-- For diagonal energies, conservation and a nonzero off-diagonal vacuum
charge matrix element force a second state with the vacuum energy. -/
theorem goldstone_finite_charge_degeneracy {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (Q Φ : ι → ι → ℂ) (o : ι)
    (hConserve : ∀ i j, ((E i : ℂ) - (E j : ℂ)) * Q i j = 0)
    (hBreak : (∑ j, (Q o j * Φ j o - Φ o j * Q j o)) ≠ 0) :
    ∃ j, j ≠ o ∧ E j = E o := by
  sorry

end Coelestis.QuantumFieldTheory
