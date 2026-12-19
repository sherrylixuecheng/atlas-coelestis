import FermionicLean.Fock.Majorana
import Mathlib

/-!
# Arbitrary-length Jordan–Wigner reduction of the transverse-field Ising chain (CD-24)

Use the imported FermionicLean spin basis and Majorana matrices. At any
site, the same-site Majorana product gives the transverse Pauli term.
On every consecutive pair, the Jordan–Wigner strings cancel to give the
nearest-neighbor Pauli interaction. Thus the open-chain Hamiltonian is
quadratic in Majoranas at every chain length, including inhomogeneous
couplings. Its Bogoliubov normal modes and characteristic polynomial
remain separate.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Fermionic Matrix
open scoped BigOperators

/-- Adding one site to the Jordan–Wigner string adds its occupation sign. -/
private lemma ising_string_sign_next {n : ℕ} (j k : Fin n) (hjk : k.val = j.val + 1)
    (s : FockIndex n) :
    stringSign k s = stringSign j s * bitSign (s j) := by
  unfold stringSign
  rw [← Finset.prod_erase_mul Finset.univ (fun i : Fin n => if i < k then bitSign (s i) else 1)
    (Finset.mem_univ j)]
  rw [← Finset.prod_erase_mul Finset.univ (fun i : Fin n => if i < j then bitSign (s i) else 1)
    (Finset.mem_univ j)]
  have hlt : j < k := by omega
  simp only [hlt, lt_self_iff_false, if_true, if_false, mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne := Finset.ne_of_mem_erase hi
  have hiff : i < k ↔ i < j := by
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    omega
  simp only [hiff]

/-- The transverse field is a same-site Majorana bilinear. -/
theorem transverse_ising_field_majoranas {n : ℕ} (j : Fin n) :
    majorana (Sum.inl j) * majorana (Sum.inr j) = Complex.I • pauliZ j := by
  rw [majorana_eq_diagonal_mul, majorana_eq_diagonal_mul,
    diagonal_mul_pauliX_mul_diagonal_mul_pauliX]
  simp only [mode, Sum.elim_inl, Sum.elim_inr, id_eq, pauliX_mul_self, Matrix.mul_one]
  ext s t
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, pauliZ]
  split_ifs with h
  · simp only [majoranaSign, stringSign_flip, bitSign_flip_self, lt_self_iff_false,
      if_false, one_mul, smul_eq_mul]
    linear_combination (Complex.I * bitSign (s j)) * stringSign_mul_self j s
  · exact (smul_zero Complex.I).symm

/-- A nearest-neighbor Ising interaction is a consecutive Majorana bilinear. -/
theorem transverse_ising_bond_majoranas {n : ℕ} (j k : Fin n) (hjk : k.val = j.val + 1) :
    majorana (Sum.inr j) * majorana (Sum.inl k) = Complex.I • (pauliX j * pauliX k) := by
  rw [majorana_eq_diagonal_mul, majorana_eq_diagonal_mul,
    diagonal_mul_pauliX_mul_diagonal_mul_pauliX]
  simp only [mode, Sum.elim_inl, Sum.elim_inr, id_eq]
  have hsign (s : FockIndex n) : majoranaSign (Sum.inr j) s *
      majoranaSign (Sum.inl k) (flip j s) = Complex.I := by
    simp only [majoranaSign, ising_string_sign_next j k hjk]
    simp only [stringSign_flip, bitSign_flip_self, lt_self_iff_false, ite_false, one_mul]
    linear_combination
      (Complex.I * (bitSign (s j) * bitSign (s j))) * stringSign_mul_self j s +
      Complex.I * bitSign_mul_self (s j)
  simp_rw [hsign]
  rw [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.one_mul]

/-- The field and bond sums of an open chain have the same quadratic Majorana representation. -/
theorem transverse_ising_open_chain_quadratic {n : ℕ} (h : Fin n → ℂ)
    (J : Fin (n - 1) → ℂ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ i, (right i).val = (left i).val + 1) :
    (∑ j, h j • pauliZ j) +
      (∑ i, J i • (pauliX (left i) * pauliX (right i))) =
    (∑ j, (h j * (-Complex.I)) • (majorana (Sum.inl j) * majorana (Sum.inr j))) +
      (∑ i, (J i * (-Complex.I)) • (majorana (Sum.inr (left i)) * majorana (Sum.inl (right i)))) := by
  have cancel (c : ℂ) : (c * (-Complex.I)) * Complex.I = c := by
    rw [mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  simp_rw [transverse_ising_field_majoranas,
    fun i => transverse_ising_bond_majoranas (left i) (right i) (hNext i), smul_smul, cancel]

end Coelestis.CondensedMatter
