import CoelestisStatements.CriticalPhenomena.IsingTransferFactorization

/-! CP-05 · Matrix factorization of the finite Ising row transfer. -/
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena

noncomputable def isingV₂ (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  Matrix.diagonal (isingRowInteraction w K)

noncomputable def isingV₁' (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  isingInterrowInteraction w K

/-- The row transfer is the product of the diagonal row factor and inter-row factor. -/
theorem ising_transfer_factorization_matrix (w : ℕ) (K : ℝ) :
    isingTorusTransfer w K = isingV₂ w K * isingV₁' w K := by
  sorry

end Coelestis.CriticalPhenomena
