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
theorem ising_string_sign_next {n : ℕ} (j k : Fin n) (hjk : k.val = j.val + 1)
    (s : FockIndex n) :
    stringSign k s = stringSign j s * bitSign (s j) := by
  sorry

/-- The transverse field is a same-site Majorana bilinear. -/
theorem transverse_ising_field_majoranas {n : ℕ} (j : Fin n) :
    majorana (Sum.inl j) * majorana (Sum.inr j) = Complex.I • pauliZ j := by
  sorry

/-- A nearest-neighbor Ising interaction is a consecutive Majorana bilinear. -/
theorem transverse_ising_bond_majoranas {n : ℕ} (j k : Fin n) (hjk : k.val = j.val + 1) :
    majorana (Sum.inr j) * majorana (Sum.inl k) = Complex.I • (pauliX j * pauliX k) := by
  sorry

/-- The field and bond sums of an open chain have the same quadratic Majorana representation. -/
theorem transverse_ising_open_chain_quadratic {n : ℕ} (h : Fin n → ℂ)
    (J : Fin (n - 1) → ℂ)
    (left right : Fin (n - 1) → Fin n) (hNext : ∀ i, (right i).val = (left i).val + 1) :
    (∑ j, h j • pauliZ j) +
      (∑ i, J i • (pauliX (left i) * pauliX (right i))) =
    (∑ j, (h j * (-Complex.I)) • (majorana (Sum.inl j) * majorana (Sum.inr j))) +
      (∑ i, (J i * (-Complex.I)) • (majorana (Sum.inr (left i)) * majorana (Sum.inl (right i)))) := by
  sorry

end Coelestis.CondensedMatter
