import CoelestisStatements.CriticalPhenomena.IsingFiniteTransferSpectrum

/-!
# CP-05 · Finite-width Kaufman dispersion bridge

The Kaufman/Jordan--Wigner route assigns a finite set of momentum modes a
one-particle dispersion `gamma`.  This statement isolates the algebraic bridge
used after that diagonalization: a many-mode eigenvalue is a sector sign times
the exponential of the summed dispersion, so its squared value is independent
of the even/odd sector sign.  The construction of `gamma`, the momentum grid,
and the sector eigenvectors remain explicit hypotheses.

Reference: Onsager (1944), Kaufman (1949), and the finite-transfer summary at
https://arxiv.org/pdf/1103.3347.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.CriticalPhenomena

/-- A finite-width free-fermion mode product has the expected dispersion square.
The sign records the parity sector and disappears after squaring. -/
theorem ising_finite_width_dispersion_sector_identity
    {ι κ : Type*} [Fintype κ]
    (eigen : ι → ℝ) (sectorSign : ι → ℝ) (gamma : κ → ℝ)
    (hsector : ∀ a, sectorSign a ^ 2 = 1)
    (hdisp : ∀ a, eigen a = sectorSign a * Real.exp (∑ k, gamma k)) :
    ∀ a, eigen a ^ 2 = Real.exp (2 * ∑ k, gamma k) := by
  sorry

/-- The same identity when the finite transfer spectrum is indexed by spin
configurations of width `w+1`. -/
theorem ising_transfer_dispersion_sector_identity
    (w : ℕ) (eigen sectorSign : (Fin (w + 1) → Bool) → ℝ)
    (gamma : Fin (w + 1) → ℝ)
    (hsector : ∀ a, sectorSign a ^ 2 = 1)
    (hdisp : ∀ a, eigen a = sectorSign a * Real.exp (∑ k, gamma k)) :
    ∀ a, eigen a ^ 2 = Real.exp (2 * ∑ k, gamma k) := by
  exact ising_finite_width_dispersion_sector_identity eigen sectorSign gamma hsector hdisp

end Coelestis.CriticalPhenomena
