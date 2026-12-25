import Coelestis.CriticalPhenomena.IsingTransferSymmetric

/-!
# Tests for CP-05 · symmetric row transfer

Width one (`w = 0`, a single periodic site) at coupling `K = log 2`. The half-weight
`exp(K/2)` squares to `2`, so the symmetric transfer matrix is `[[4, 1], [1, 4]]` on the two
spin rows.

**Known answers.** Entries `4` (aligned rows) and `1` (opposite rows); at `K = 0` every entry
is `1`.

**Witness.** The positive vector `v = (1, 1)` is an eigenvector with eigenvalue `r = 5`, so
`ising_transfer_eigenvector_from_symmetric` gives a positive eigenvector of the original
periodic transfer with the same eigenvalue.
-/

open Coelestis.CriticalPhenomena
open CondensedMatter (IsingModel)
open scoped Matrix

namespace Coelestis.CriticalPhenomena.IsingTransferSymmetricTest

private def up : Fin 1 → Bool := fun _ => true
private def dn : Fin 1 → Bool := fun _ => false

private lemma cfg (a : Fin 1 → Bool) : a = up ∨ a = dn := by
  cases h : a 0
  · right; funext i; fin_cases i; simpa [dn] using h
  · left; funext i; fin_cases i; simpa [up] using h

private lemma sum_cfg (f : (Fin 1 → Bool) → ℝ) : ∑ a, f a = f up + f dn := by
  have : (Finset.univ : Finset (Fin 1 → Bool)) = {up, dn} := by decide
  rw [this, Finset.sum_pair (by decide)]

private lemma half_sq : Real.exp (Real.log 2 / 2) * Real.exp (Real.log 2 / 2) = 2 := by
  rw [← Real.exp_add, show Real.log 2 / 2 + Real.log 2 / 2 = Real.log 2 by ring,
    Real.exp_log (by norm_num)]

private lemma entry (a b : Fin 1 → Bool) :
    isingTransferSymmetric 0 (Real.log 2) a b = if a = b then 4 else 1 := by
  have hnext : ∀ x : Fin (0 + 1), isingSymmetricNext x = x :=
    fun x => Subsingleton.elim (α := Fin 1) _ _
  have hs : ∀ c : Bool, IsingModel.spin c * IsingModel.spin c = 1 := by
    intro c; cases c <;> norm_num [IsingModel.spin]
  have hd : ∀ c : Fin 1 → Bool, isingTransferDiagonal 0 (Real.log 2) c =
      Real.exp (Real.log 2 / 2) := by
    intro c
    simp [isingTransferDiagonal, hnext, hs]
  unfold isingTransferSymmetric
  rw [hd, hd, half_sq, Fin.sum_univ_one]
  rcases cfg a with rfl | rfl <;> rcases cfg b with rfl | rfl <;>
    simp [up, dn, IsingModel.spin, Real.exp_neg, Real.exp_log, show up ≠ dn by decide,
      show dn ≠ up by decide] <;> norm_num

/-- **Known answers.** Aligned and opposite entries at `K = log 2`, and the `K = 0` entry. -/
example : isingTransferSymmetric 0 (Real.log 2) up up = 4 ∧
    isingTransferSymmetric 0 (Real.log 2) up dn = 1 ∧
    isingTransferSymmetric 0 0 up dn = 1 := by
  refine ⟨by simp [entry], by simp [entry, show up ≠ dn by decide], ?_⟩
  simp [isingTransferSymmetric, isingTransferDiagonal]

/-- `(1, 1)` is a positive eigenvector of the symmetric transfer with eigenvalue `5`. -/
private lemma eig : isingTransferSymmetric 0 (Real.log 2) *ᵥ (fun _ => (1 : ℝ)) =
    (5 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, entry, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [sum_cfg (fun x => if a = x then (4 : ℝ) else 1)]
  rcases cfg a with rfl | rfl <;> simp [show up ≠ dn by decide, show dn ≠ up by decide] <;>
    norm_num

/-- **Witness.** The gauge transform of `(1, 1)` is a positive eigenvector of the original
periodic transfer matrix with eigenvalue `5`. -/
example : (∀ i, 0 < isingTransferDiagonal 0 (Real.log 2) i * 1) ∧
    isingTorusTransfer 0 (Real.log 2) *ᵥ (fun i => isingTransferDiagonal 0 (Real.log 2) i * 1) =
      (5 : ℝ) • (fun i => isingTransferDiagonal 0 (Real.log 2) i * 1) :=
  ising_transfer_eigenvector_from_symmetric 0 (Real.log 2) 5 (fun _ => 1) (fun _ => one_pos) eig

end Coelestis.CriticalPhenomena.IsingTransferSymmetricTest
