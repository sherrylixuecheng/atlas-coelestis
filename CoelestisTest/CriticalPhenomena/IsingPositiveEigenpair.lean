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

namespace IPTest
open Coelestis.CriticalPhenomena
open scoped Matrix

example : ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin 2 → Bool) → ℝ,
    (∀ i, 0 < v i) ∧ isingTorusTransfer 1 (1 / 2) *ᵥ v = r • v :=
  ising_transfer_positive_eigenpair 1 (1 / 2)

-- Two-site torus row, all spins down, K = 1/2: exp(K · (2 + 2)) = exp 2.
example : isingTorusTransfer 1 (1 / 2) (fun _ => false) (fun _ => false) = Real.exp 2 := by
  simp [isingTorusTransfer, CondensedMatter.IsingModel.spin]
  norm_num

end IPTest
