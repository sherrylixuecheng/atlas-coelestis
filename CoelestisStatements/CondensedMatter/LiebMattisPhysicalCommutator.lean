import CoelestisStatements.CondensedMatter.LiebMattisSectorLadder

/-!
# CD-22 · Physical spin ladder commutator in the finite occupation basis

For spin one-half on a finite site set, lower by taking the transpose of
the one-spin deletion matrix. In the sector with (r+1) down sites the
raising–lowering commutator is twice the magnetization times the identity.
Common upper and lower one-step neighbors occur in matching pairs for
distinct configurations. On the diagonal, the counts are the numbers of
up and down spins respectively. This identifies the commutator for the
same matrices that intertwine the weighted exchange Hamiltonians.
Reference multiplet identification and energy ordering remain separate.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open QM.ManyBody Matrix Finset
open scoped BigOperators

/-- The finite spin-half ladder commutator equals twice the magnetization. -/
theorem lieb_mattis_physical_ladder_commutator {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) :
    liebMattisRaise (V := V) (r + 1) * (liebMattisRaise (r + 1))ᵀ -
        (liebMattisRaise r)ᵀ * liebMattisRaise r =
      ((Fintype.card V : ℝ) - 2 * ((r + 1 : ℕ) : ℝ)) •
        (1 : Matrix (SpinSector V (r + 1)) (SpinSector V (r + 1)) ℝ) := by
  sorry

/-- Lowering sends a nonzero positive-magnetization eigenvector of the physical
Heisenberg sector Hamiltonian to a nonzero eigenvector at the same energy. -/
theorem lieb_mattis_physical_descent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ)
    (v : SpinSector V (r + 1) → ℝ) (E : ℝ)
    (hv : v ≠ 0) (hMag : 2 * (r + 1) < Fintype.card V)
    (hEig : heisenberg G A J (r + 1) *ᵥ v = E • v) :
    (liebMattisRaise (r + 1))ᵀ *ᵥ v ≠ 0 ∧
      heisenberg G A J (r + 2) *ᵥ ((liebMattisRaise (r + 1))ᵀ *ᵥ v) =
        E • ((liebMattisRaise (r + 1))ᵀ *ᵥ v) := by
  sorry

end Coelestis.CondensedMatter
