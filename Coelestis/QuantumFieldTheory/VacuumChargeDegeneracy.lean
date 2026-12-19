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
  classical
  by_contra h
  apply hBreak
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = o
  · subst j
    ring
  · have hE : E j ≠ E o := fun he => h ⟨j, hj, he⟩
    have hC : (E j : ℂ) ≠ E o := Complex.ofReal_injective.ne hE
    have h1 := (mul_eq_zero.mp (hConserve j o)).resolve_left (sub_ne_zero.mpr hC)
    have h2 := (mul_eq_zero.mp (hConserve o j)).resolve_left (sub_ne_zero.mpr hC.symm)
    simp [h1, h2]

end Coelestis.QuantumFieldTheory
