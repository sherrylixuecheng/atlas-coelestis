import CoelestisStatements.CriticalPhenomena.IsingVerticalWalsh
import CoelestisStatements.CriticalPhenomena.IsingPeriodicMajorana

/-!
# CP-05 · From Walsh masks to the periodic Majorana generator

A true Walsh mask bit is an occupied Fock mode. Relabel the horizontal
bond matrices and extend their entries from real to complex numbers.
The two mask toggles are precisely the two Pauli flips, and the sign of
the character under global spin reversal is the fermionic parity sign.
The even-sector sum consequently has the antiperiodic closing sign.
This is a change of basis at the generator level, with no diagonalization
of the full transfer matrix. See Kastening, arXiv:cond-mat/0111380v2,
equations (13)–(19) and (25)–(30).
-/

set_option autoImplicit false
open Fermionic Matrix
namespace Coelestis.CriticalPhenomena

/-- Identify Fock occupations with Walsh masks, preserving the site order. -/
def isingWalshFock (n : ℕ) : FockIndex n ≃ (Fin n → Bool) where
  toFun s i := decide (s i = 1)
  invFun m i := if m i then 1 else 0
  left_inv s := by
    funext i
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (s i) with h | h <;> simp [h]
  right_inv m := by
    funext i
    cases h : m i <;> simp [h]

/-- The real mask permutation, relabelled on the Fock basis and complexified. -/
noncomputable def isingWalshComplexBond (w : ℕ) (i : Fin (w+1)) :
    Matrix (FockIndex (w+1)) (FockIndex (w+1)) ℂ :=
  fun s t => ↑(isingWalshBond w i (isingWalshFock (w+1) s) (isingWalshFock (w+1) t))

/-- Global spin reversal acts on each character by its Fock parity entry. -/
theorem ising_walsh_flip_parity (w : ℕ) (s : FockIndex (w+1)) (a : Fin (w+1) → Bool) :
    (isingWalsh w (isingWalshFock (w+1) s) (isingRowFlip a) : ℂ) =
      parity s s * (isingWalsh w (isingWalshFock (w+1) s) a : ℂ) := by
  sorry

/-- The two mask toggles coincide with the two Pauli flips, including a self-bond. -/
theorem ising_walsh_bond_pauli (w : ℕ) (i : Fin (w+1)) :
    isingWalshComplexBond w i = pauliX i * pauliX (Fin.lastCases 0 Fin.succ i) := by
  sorry

/-- Every horizontal bond in the even Walsh sector, with the periodic seam counted once. -/
theorem ising_walsh_bonds_even_majoranas (n : ℕ) (v : FockIndex (n+2) → ℂ)
    (hv : parity *ᵥ v = v) :
    (∑ i : Fin (n+2), isingWalshComplexBond (n+1) i) *ᵥ v =
      ((∑ j : Fin (n+1), (-Complex.I) • (majorana (Sum.inr j.castSucc) *
        majorana (Sum.inl j.succ))) +
        Complex.I • (majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0))) *ᵥ v := by
  sorry

end Coelestis.CriticalPhenomena
