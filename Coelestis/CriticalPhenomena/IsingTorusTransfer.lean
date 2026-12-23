import PhyslibAlpha.CondensedMatter.IsingModel.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports PhyslibAlpha.CondensedMatter.IsingModel.Basic. -/
/-!
# Periodic square-lattice Ising partition function as a transfer trace (CP-40)

The finite, zero-field, isotropic Ising model has width `w + 1`, height `h + 1`,
and coupling `K = β J`. Each site supplies its positive horizontal and vertical
nearest-neighbour bond, with periodic indices. At sizes one or two this convention
retains the resulting self-bonds or parallel bonds. The transfer matrix assigns
the horizontal weight to the source row and the vertical weight to the pair of
successive rows. Factoring the Boltzmann weight into row weights and summing over
intermediate rows identifies the partition function with a trace. This is a step
toward CP-05. The leading-eigenvalue formula and thermodynamic limit require
additional arguments.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

-- `Fin.lastCases 0 Fin.succ` advances periodically, wrapping the last site to zero.
-- Inline it so the proof and challenge elaborate the same successor expression.

/-- The real row transfer matrix, with horizontal bonds charged to the source row. -/
noncomputable def isingTorusTransfer (w : ℕ) (K : ℝ) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b => Real.exp (K * (∑ x,
    (IsingModel.spin (a x) * IsingModel.spin (a (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (a x) * IsingModel.spin (b x))))

/-- The periodic partition function, summed over all spin configurations. -/
noncomputable def isingTorusPartition (w h : ℕ) (K : ℝ) : ℝ :=
  ∑ σ : Fin (h + 1) → Fin (w + 1) → Bool, Real.exp (K * (∑ y, ∑ x,
    (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
      IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))))

private theorem sum_rows_succ {α : Type} [Fintype α] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ) :
    ∑ σ, f σ = ∑ a : α, ∑ σ : Fin n → α, f (Fin.cons a σ) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
  rw [← (Equiv.sum_comp e f), Fintype.sum_prod_type]
  rfl

/-- Weight of a path with `n` bonds, including both endpoints. -/
private noncomputable def pathProduct {α : Type} {n : ℕ} (T : Matrix α α ℝ)
    (rows : Fin (n + 1) → α) : ℝ :=
  ∏ i : Fin n, T (rows i.castSucc) (rows i.succ)

private theorem pathProduct_cons {α : Type} {n : ℕ} (T : Matrix α α ℝ)
    (a : α) (rows : Fin (n + 1) → α) :
    pathProduct T (Fin.cons a rows) = T a (rows 0) * pathProduct T rows := by
  rw [pathProduct, Fin.prod_univ_succ, pathProduct]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  congr 1

private theorem pow_apply_eq_pathSum {α : Type} [Fintype α] [DecidableEq α]
    (T : Matrix α α ℝ) (n : ℕ) (a b : α) :
    (T ^ (n + 1)) a b =
      ∑ rows : Fin n → α, pathProduct T (Fin.cons a (Fin.snoc rows b)) := by
  induction n generalizing a with
  | zero =>
      rw [pow_one, Fintype.sum_unique, pathProduct, Fin.prod_univ_one]
      change T a b = T a (Fin.snoc (α := fun _ => α) (default : Fin 0 → α) b (Fin.last 0))
      rw [Fin.snoc_last]
  | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, sum_rows_succ]
      apply Finset.sum_congr rfl
      intro c _
      rw [ih, Finset.mul_sum]
      simp [← Fin.cons_snoc_eq_snoc_cons, pathProduct_cons]

/-- Periodic closure in the row direction turns the transfer product into a trace. -/
theorem isingTorusPartition_eq_trace (w h : ℕ) (K : ℝ) :
    isingTorusPartition w h K = Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  classical
  let T := isingTorusTransfer w K
  unfold isingTorusPartition
  calc
    _ = ∑ σ : Fin (h + 1) → Fin (w + 1) → Bool,
        ∏ y, T (σ y) (σ (Fin.lastCases 0 Fin.succ y)) := by
      apply Finset.sum_congr rfl
      intro σ _
      simp only [T, isingTorusTransfer, Finset.mul_sum, Real.exp_sum]
    _ = ∑ σ : Fin (h + 1) → Fin (w + 1) → Bool,
        pathProduct T (Fin.snoc σ (σ 0)) := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold pathProduct
      apply Finset.prod_congr rfl
      intro y _
      rw [Fin.snoc_castSucc]
      congr 1
      cases y using Fin.lastCases with
      | last => simp
      | cast y => simp [← Fin.castSucc_succ]
    _ = _ := by
      rw [sum_rows_succ]
      simp only [Fin.cons_zero, ← Fin.cons_snoc_eq_snoc_cons, ← pow_apply_eq_pathSum,
        Matrix.trace, Matrix.diag_apply, T]

end Coelestis.CriticalPhenomena
