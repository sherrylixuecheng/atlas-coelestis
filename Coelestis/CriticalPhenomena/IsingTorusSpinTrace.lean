import Coelestis.CriticalPhenomena.IsingTorusTransfer
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# CP-06 · Finite-torus Ising spin correlation as a transfer trace

Use the isotropic, zero-field torus convention in CP-40, with `w + 1` columns
and `h + 1` rows. Two signed spin observables at arbitrary sites multiply the
finite Boltzmann weight. On each source row, the row multiplier is the product
of the signs of the selected sites on that row. The rows can coincide, in
which case both signs are inserted on one row. The trace of the ordered
product of these modified transfer matrices, divided by the unmodified
partition trace, is the normalized spin correlation.

Factoring the Boltzmann weight across edges between rows and using a finite
path-sum expansion gives the trace. This supplies the spin-insertion
starting point for a determinant calculation. Fermionic reduction,
identification with the infinite-volume diagonal Toeplitz determinant,
and the Szegő limit are separate steps.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

/-- The finite Ising Boltzmann expectation of the product of two signed spins. -/
noncomputable def isingTorusSpinCorrelation (w h : ℕ) (K : ℝ)
    (y₁ y₂ : Fin (h + 1)) (x₁ x₂ : Fin (w + 1)) : ℝ :=
  (∑ σ : Fin (h + 1) → Fin (w + 1) → Bool,
    (IsingModel.spin (σ y₁ x₁) * IsingModel.spin (σ y₂ x₂)) *
      Real.exp (K * (∑ y, ∑ x,
        (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
          IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x))))) /
    isingTorusPartition w h K

/-- The transfer factor from a row, with each spin inserted at its own source row. -/
noncomputable def isingTorusSpinTransfer (w h : ℕ) (K : ℝ)
    (y₁ y₂ : Fin (h + 1)) (x₁ x₂ : Fin (w + 1)) (y : Fin (h + 1)) :
    Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ :=
  fun a b =>
    ((if y = y₁ then IsingModel.spin (a x₁) else 1) *
      (if y = y₂ then IsingModel.spin (a x₂) else 1)) * isingTorusTransfer w K a b

private theorem rowFunction_sum_cons {α : Type*} [Fintype α] (n : ℕ)
    (f : (Fin (n + 1) → α) → ℝ) :
    ∑ σ, f σ = ∑ a : α, ∑ σ : Fin n → α, f (Fin.cons a σ) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => α)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

private noncomputable def orderedPathProduct {α : Type*} {n : ℕ}
    (T : Fin n → Matrix α α ℝ) (rows : Fin (n + 1) → α) : ℝ :=
  ∏ i : Fin n, T i (rows i.castSucc) (rows i.succ)

private theorem orderedPathProduct_cons {α : Type*} {n : ℕ}
    (T : Fin (n + 1) → Matrix α α ℝ) (a : α) (rows : Fin (n + 1) → α) :
    orderedPathProduct T (Fin.cons a rows) =
      T 0 a (rows 0) * orderedPathProduct (fun i => T i.succ) rows := by
  rw [orderedPathProduct, Fin.prod_univ_succ, orderedPathProduct]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
  congr 1

private theorem matrixProduct_apply_eq_orderedPathSum {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (T : Fin (n + 1) → Matrix α α ℝ) (a b : α) :
    (List.ofFn T).prod a b =
      ∑ rows : Fin n → α, orderedPathProduct T (Fin.cons a (Fin.snoc rows b)) := by
  induction n generalizing a with
  | zero =>
      rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        Fintype.sum_unique, orderedPathProduct, Fin.prod_univ_one]
      change T 0 a b = T 0 a (Fin.snoc (α := fun _ : Fin 1 => α) (default : Fin 0 → α) b (Fin.last 0))
      rw [Fin.snoc_last]
  | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, rowFunction_sum_cons]
      apply Finset.sum_congr rfl
      intro c _
      rw [ih, Finset.mul_sum]
      simp [← Fin.cons_snoc_eq_snoc_cons, orderedPathProduct_cons]

private theorem matrixProduct_trace_eq_orderedCycles {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (T : Fin (n + 1) → Matrix α α ℝ) :
    Matrix.trace (List.ofFn T).prod =
      ∑ σ : Fin (n + 1) → α, ∏ y, T y (σ y) (σ (Fin.lastCases 0 Fin.succ y)) := by
  calc
    Matrix.trace (List.ofFn T).prod =
        ∑ σ : Fin (n + 1) → α, orderedPathProduct T (Fin.snoc σ (σ 0)) := by
      rw [rowFunction_sum_cons]
      simp only [Fin.cons_zero, ← Fin.cons_snoc_eq_snoc_cons,
        ← matrixProduct_apply_eq_orderedPathSum, Matrix.trace, Matrix.diag_apply]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold orderedPathProduct
      apply Finset.prod_congr rfl
      intro y _
      rw [Fin.snoc_castSucc]
      congr 1
      cases y using Fin.lastCases with
      | last => simp
      | cast y => simp [← Fin.castSucc_succ]

/-- The two-point Ising correlation equals the trace with spin insertions divided
by the positive unmodified transfer trace. -/
theorem ising_torus_spinCorrelation_eq_transferTrace (w h : ℕ) (K : ℝ)
    (y₁ y₂ : Fin (h + 1)) (x₁ x₂ : Fin (w + 1)) :
    0 < Matrix.trace (isingTorusTransfer w K ^ (h + 1)) ∧
    isingTorusSpinCorrelation w h K y₁ y₂ x₁ x₂ =
      Matrix.trace (List.ofFn (isingTorusSpinTransfer w h K y₁ y₂ x₁ x₂)).prod /
        Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  classical
  rw [← isingTorusPartition_eq_trace]
  refine ⟨?_, ?_⟩
  · unfold isingTorusPartition
    exact Finset.sum_pos (fun σ _ => Real.exp_pos _) Finset.univ_nonempty
  · unfold isingTorusSpinCorrelation
    congr 1
    rw [matrixProduct_trace_eq_orderedCycles]
    apply Finset.sum_congr rfl
    intro σ _
    have hWeight :
        Real.exp (K * (∑ y, ∑ x,
          (IsingModel.spin (σ y x) * IsingModel.spin (σ y (Fin.lastCases 0 Fin.succ x)) +
            IsingModel.spin (σ y x) * IsingModel.spin (σ (Fin.lastCases 0 Fin.succ y) x)))) =
          ∏ y, isingTorusTransfer w K (σ y) (σ (Fin.lastCases 0 Fin.succ y)) := by
      simp only [isingTorusTransfer, Finset.mul_sum, Real.exp_sum]
    rw [hWeight]
    simp only [isingTorusSpinTransfer, Finset.prod_mul_distrib]
    have hSpin (row : Fin (h + 1)) (col : Fin (w + 1)) :
        (∏ y : Fin (h + 1), if y = row then IsingModel.spin (σ y col) else 1) =
          IsingModel.spin (σ row col) := by
      rw [Finset.prod_eq_single row]
      · simp
      · intro y _ hy
        simp [hy]
      · simp
    rw [hSpin, hSpin]

end Coelestis.CriticalPhenomena
