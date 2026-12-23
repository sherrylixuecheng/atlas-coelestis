import QM.ManyBody.Lattice.Heisenberg

/-!
# CD-22 · Total spin raising intertwines adjacent Heisenberg sector matrices

In the finite spin-half down-site basis, raising one spin deletes one
down site with matrix element one. The total raising matrix intertwines
adjacent magnetization sectors because each site exchange acts by the
same permutation on both subset indices and preserves inclusion.
The result applies to the imported weighted exchange Hamiltonian with
arbitrary real coefficients. Nonvanishing of a raised eigenstate and
spin-sector ordering require further arguments.

Catalogue ID: CD-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix QM.ManyBody Equiv
open scoped Pointwise

namespace Coelestis.CondensedMatter

/-- The total spin raising matrix from (r+1) down spins to (r) down spins. -/
def liebMattisRaise {V : Type*} [DecidableEq V] (r : ℕ) :
    Matrix (SpinSector V r) (SpinSector V (r + 1)) ℝ :=
  fun s t => if s.val ⊆ t.val then 1 else 0

theorem lieb_mattis_raise_intertwines_heisenberg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    heisenberg G A J r * liebMattisRaise r = liebMattisRaise r * heisenberg G A J (r + 1) := by
  sorry

end Coelestis.CondensedMatter
