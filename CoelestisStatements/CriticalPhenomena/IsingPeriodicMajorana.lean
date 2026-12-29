import CoelestisStatements.CondensedMatter.TransverseIsingJordanWigner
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
  sorry

/-- The periodic sum includes every interior bond and the closing bond. -/
theorem ising_periodic_bonds_majoranas (n : ℕ) :
    (∑ j : Fin (n+1), pauliX j.castSucc * pauliX j.succ) +
      pauliX (Fin.last (n+1)) * pauliX 0 =
    (∑ j : Fin (n+1), (-Complex.I) • (majorana (Sum.inr j.castSucc) *
      majorana (Sum.inl j.succ))) +
      Complex.I • ((majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0)) * parity) := by
  sorry

/-- In the even sector the closing Majorana bilinear enters with the opposite sign. -/
theorem ising_periodic_bonds_even_majoranas (n : ℕ) (v : FockIndex (n+2) → ℂ)
    (hv : parity *ᵥ v = v) :
    ((∑ j : Fin (n+1), pauliX j.castSucc * pauliX j.succ) +
      pauliX (Fin.last (n+1)) * pauliX 0) *ᵥ v =
    ((∑ j : Fin (n+1), (-Complex.I) • (majorana (Sum.inr j.castSucc) *
      majorana (Sum.inl j.succ))) +
      Complex.I • (majorana (Sum.inr (Fin.last (n+1))) * majorana (Sum.inl 0))) *ᵥ v := by
  sorry

end Coelestis.CriticalPhenomena
