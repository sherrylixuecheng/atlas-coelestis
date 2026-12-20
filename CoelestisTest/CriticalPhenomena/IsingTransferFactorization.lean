import Coelestis.CriticalPhenomena.IsingTransferFactorization
set_option autoImplicit false
namespace Coelestis.CriticalPhenomena
example (w : ℕ) (K : ℝ) (a b : Fin (w + 1) → Bool) :
    isingTorusTransfer w K a b = isingRowInteraction w K a * isingInterrowInteraction w K a b := by
  exact ising_transfer_factorization w K a b
end Coelestis.CriticalPhenomena
