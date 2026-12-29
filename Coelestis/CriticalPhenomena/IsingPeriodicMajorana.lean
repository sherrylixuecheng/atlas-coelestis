import Coelestis.CondensedMatter.TransverseIsingJordanWigner
import FermionicLean.Fock.Parity

/-!
# CP-05 · Periodic Ising bonds in the Jordan–Wigner representation

For a row of length `n + 2`, the adjacent Pauli X bonds use the open-chain
Majorana identity. On the closing bond the string covers every site except
the last, whose local sign completes the global parity. On an even vector
this gives the opposite sign to the adjacent bonds. At length two both
oriented bonds are retained. This is the generator identity underlying
Kastening, arXiv:cond-mat/0111380v2, equations (29)–(30), after exchanging
the spin axes. The exponential factorization and the spectrum are separate.
-/

set_option autoImplicit false
open Fermionic Matrix
namespace Coelestis.CriticalPhenomena

/-- The closing bond carries the full parity operator on the right. -/
theorem ising_periodic_boundary_majoranas (n : ℕ) :
    pauliX (Fin.last (n+1)) * pauliX 0 =
      Complex.I • ((majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0)) * parity) := by
  let l := Fin.last (n+1)
  have hlast (s : FockIndex (n+2)) : stringSign l s * bitSign (s l) = paritySign s := by
    unfold stringSign paritySign
    rw [← Finset.prod_erase_mul Finset.univ (fun j => bitSign (s j)) (Finset.mem_univ l),
      ← Finset.prod_erase_mul Finset.univ (fun j => if j < l then bitSign (s j) else 1)
        (Finset.mem_univ l)]
    simp only [lt_self_iff_false, ite_false, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hjl : j < l := lt_of_le_of_ne (Fin.le_last j) (Finset.ne_of_mem_erase hj)
    simp only [hjl, ite_true]
  rw [majorana_eq_diagonal_mul, majorana_eq_diagonal_mul,
    diagonal_mul_pauliX_mul_diagonal_mul_pauliX]
  simp only [mode, Sum.elim_inl, Sum.elim_inr, id_eq, parity]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, pauliX_mul_diagonal,
    ← Matrix.mul_assoc (pauliX _), pauliX_mul_diagonal, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.smul_mul]
  suffices h : Complex.I • Matrix.diagonal (fun s : FockIndex (n+2) =>
      (majoranaSign (Sum.inr l) s * majoranaSign (Sum.inl 0) (flip l s)) *
        paritySign (flip 0 (flip l s))) = 1 by
    rw [h, Matrix.one_mul]
  ext s t
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs
  · simp only [majoranaSign, paritySign_flip, neg_neg, show ∀ a : FockIndex (n+2),
      stringSign 0 a = 1 by simp [stringSign], mul_one, mul_assoc, hlast,
      paritySign_mul_self, Complex.I_mul_I, mul_neg, neg_neg]
  · simp

/-- The periodic sum includes every interior bond and the closing bond. -/
theorem ising_periodic_bonds_majoranas (n : ℕ) :
    (∑ j : Fin (n+1), pauliX j.castSucc * pauliX j.succ) +
      pauliX (Fin.last (n+1)) * pauliX 0 =
    (∑ j : Fin (n+1), (-Complex.I) • (majorana (Sum.inr j.castSucc) *
      majorana (Sum.inl j.succ))) +
      Complex.I • ((majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0)) * parity) := by
  rw [ising_periodic_boundary_majoranas]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Coelestis.CondensedMatter.transverse_ising_bond_majoranas j.castSucc j.succ rfl,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- In the even sector the closing Majorana bilinear enters with the opposite sign. -/
theorem ising_periodic_bonds_even_majoranas (n : ℕ) (v : FockIndex (n+2) → ℂ)
    (hv : parity *ᵥ v = v) :
    ((∑ j : Fin (n+1), pauliX j.castSucc * pauliX j.succ) +
      pauliX (Fin.last (n+1)) * pauliX 0) *ᵥ v =
    ((∑ j : Fin (n+1), (-Complex.I) • (majorana (Sum.inr j.castSucc) *
      majorana (Sum.inl j.succ))) +
      Complex.I • (majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0))) *ᵥ v := by
  rw [ising_periodic_bonds_majoranas, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv]

end Coelestis.CriticalPhenomena
