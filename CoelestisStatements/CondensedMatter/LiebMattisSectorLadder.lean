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

private theorem spinHalfBond_raise {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (r : ℕ) :
    spinHalfBond (r := r) x y * liebMattisRaise r =
      liebMattisRaise r * spinHalfBond (r := r + 1) x y := by
  classical
  ext s t
  have swap_smul_twice {k : ℕ} (u : SpinSector V k) :
      swap x y • (swap x y • u) = u := by
    rw [← mul_smul, Equiv.swap_mul_self, one_smul]
  have eq_swap_iff (u : SpinSector V (r + 1)) :
      t = swap x y • u ↔ u = swap x y • t := by
    constructor <;> rintro rfl <;> exact (swap_smul_twice _).symm
  have hsubset : swap x y • s.val ⊆ t.val ↔ s.val ⊆ swap x y • t.val := by
    rw [Finset.smul_finset_subset_iff, swap_inv]
  simp only [Matrix.mul_apply, spinHalfBond, sub_mul, mul_sub, Finset.sum_sub_distrib,
    eq_swap_iff, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [eq_comm, liebMattisRaise, hsubset, mul_comm]

theorem lieb_mattis_raise_intertwines_heisenberg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (J : V → V → ℝ) (r : ℕ) :
    heisenberg G A J r * liebMattisRaise r = liebMattisRaise r * heisenberg G A J (r + 1) := by
  classical
  have hsum (k : ℕ) : heisenberg G A J k =
      ∑ p ∈ spinBonds G A, J p.1 p.2 • spinHalfBond p.1 p.2 := by
    ext s t
    simp [heisenberg, smul_eq_mul]
  simp only [hsum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    spinHalfBond_raise]

end Coelestis.CondensedMatter
