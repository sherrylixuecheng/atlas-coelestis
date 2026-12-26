import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# KN-01 (counterexample draft) · When the mean rate is the mass-action rate of the means

**Theory and setting.** A vessel divided into finitely many cells with volume fractions `w i`,
`Σ w i = 1`, and local concentrations `a i`, `b i` that each obey the local bimolecular law
`k a i b i`. Separately, a single well-mixed compartment holding `x` molecules, where the
combinatorial propensity of `2A → P` is `k x (x − 1)`.

**Result.** The mean rate exceeds the mass-action rate of the mean concentrations by `k` times the
spatial covariance, so the two agree exactly when the covariance vanishes. Segregated reactants
give mean rate zero at positive means. One molecule of `A` cannot react with itself, while
`k x² = k > 0`; the relative discrepancy of the two laws is `1/x`.

**Proof sketch.** Expand the covariance and use `Σ w i = 1`. The two-cell witness and the
one-molecule witness are finite computations.

Catalogue id: KN-01. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Finset

/-- Volume-averaged value of a cell quantity. -/
noncomputable def cellMean {ι : Type*} [Fintype ι] (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

/-- The mean bimolecular rate is the mass-action rate of the means plus `k` times the covariance. -/
theorem mean_bimolecular_rate_eq {ι : Type*} [Fintype ι] (k : ℝ) (w a b : ι → ℝ)
    (hVolume : ∑ i, w i = 1) :
    cellMean w (fun i => k * (a i * b i)) =
      k * (cellMean w a * cellMean w b) +
        k * cellMean w (fun i => (a i - cellMean w a) * (b i - cellMean w b)) := by
  sorry

/-- Segregation counterexample: nonnegative concentrations in two half-cells with zero mean rate
and positive mass-action rate of the means. -/
theorem segregated_reactants_counterexample (k : ℝ) (hRate : 0 < k) :
    ∃ w a b : Fin 2 → ℝ, (∀ i, 0 ≤ w i ∧ 0 ≤ a i ∧ 0 ≤ b i) ∧ ∑ i, w i = 1 ∧
      cellMean w (fun i => k * (a i * b i)) = 0 ∧ 0 < k * (cellMean w a * cellMean w b) := by
  sorry

/-- For `2A → P` with one molecule the number of ordered reactant pairs is zero while `x²` is
one. -/
theorem single_molecule_pair_counterexample (k : ℝ) (hRate : 0 < k) :
    k * ((1 : ℕ).descFactorial 2 : ℝ) = 0 ∧ 0 < k * ((1 : ℕ) : ℝ) ^ 2 := by
  sorry

/-- The combinatorial propensity differs from `k x²` by the relative amount `1/x`. -/
theorem pair_propensity_relative_error (k x : ℝ) (hRate : k ≠ 0) (hCount : x ≠ 0) :
    (k * x ^ 2 - k * (x * (x - 1))) / (k * x ^ 2) = 1 / x := by
  sorry

end Coelestis.Kinetics
