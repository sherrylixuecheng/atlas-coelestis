import CoelestisStatements.CriticalPhenomena.IsingTorusTransfer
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

/-- The two-point Ising correlation equals the trace with spin insertions divided
by the positive unmodified transfer trace. -/
theorem ising_torus_spinCorrelation_eq_transferTrace (w h : ℕ) (K : ℝ)
    (y₁ y₂ : Fin (h + 1)) (x₁ x₂ : Fin (w + 1)) :
    0 < Matrix.trace (isingTorusTransfer w K ^ (h + 1)) ∧
    isingTorusSpinCorrelation w h K y₁ y₂ x₁ x₂ =
      Matrix.trace (List.ofFn (isingTorusSpinTransfer w h K y₁ y₂ x₁ x₂)).prod /
        Matrix.trace (isingTorusTransfer w K ^ (h + 1)) := by
  sorry

end Coelestis.CriticalPhenomena
