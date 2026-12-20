import Coelestis.CriticalPhenomena.IsingPositiveEigenpair

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open scoped Matrix

example : isingTransferSymmetric 0 0 (fun _ => false) (fun _ => true) = 1 := by
  simp [isingTransferSymmetric, isingTransferDiagonal]

example : ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin 1 → Bool) → ℝ,
    (∀ i, 0 < v i) ∧ isingTorusTransfer 0 0 *ᵥ v = r • v :=
  ising_transfer_positive_eigenpair 0 0

end Coelestis.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

#check ising_transfer_positive_eigenpair_exists

end Coelestis.CriticalPhenomena
