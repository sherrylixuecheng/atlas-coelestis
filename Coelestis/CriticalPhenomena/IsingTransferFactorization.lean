import Coelestis.CriticalPhenomena.IsingTorusTransfer

/-! CP-05 · Row-transfer factorization into horizontal and inter-row weights. -/
set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.CriticalPhenomena
open CondensedMatter (IsingModel)

noncomputable def isingRowInteraction (w : ℕ) (K : ℝ) (a : Fin (w + 1) → Bool) : ℝ :=
  Real.exp (K * ∑ x, IsingModel.spin (a x) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ x)))

noncomputable def isingInterrowInteraction (w : ℕ) (K : ℝ)
    (a b : Fin (w + 1) → Bool) : ℝ :=
  Real.exp (K * ∑ x, IsingModel.spin (a x) * IsingModel.spin (b x))

/-! Proof module. -/
theorem ising_transfer_factorization (w : ℕ) (K : ℝ)
    (a b : Fin (w + 1) → Bool) :
    isingTorusTransfer w K a b = isingRowInteraction w K a * isingInterrowInteraction w K a b := by
  unfold isingTorusTransfer isingRowInteraction isingInterrowInteraction
  rw [← Real.exp_add]
  congr 1
  rw [Finset.sum_add_distrib, Finset.mul_add]

end Coelestis.CriticalPhenomena
