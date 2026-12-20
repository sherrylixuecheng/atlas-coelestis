import Coelestis.CriticalPhenomena.IsingTransferFactorizationMatrices
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
example (w : ℕ) (K : ℝ) : isingTorusTransfer w K = isingV₂ w K * isingV₁' w K := by
  exact ising_transfer_factorization_matrix w K
end Coelestis.CriticalPhenomena
