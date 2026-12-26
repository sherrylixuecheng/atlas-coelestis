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
  have hExpand : cellMean w (fun i => (a i - cellMean w a) * (b i - cellMean w b)) =
      ∑ i, w i * (a i * b i) - cellMean w b * ∑ i, w i * a i -
        cellMean w a * ∑ i, w i * b i + cellMean w a * cellMean w b * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    unfold cellMean
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hRate : cellMean w (fun i => k * (a i * b i)) = k * ∑ i, w i * (a i * b i) := by
    rw [Finset.mul_sum]
    unfold cellMean
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hA : ∑ i, w i * a i = cellMean w a := rfl
  have hB : ∑ i, w i * b i = cellMean w b := rfl
  rw [hExpand, hRate, hVolume, hA, hB]
  ring

/-- Segregation counterexample: nonnegative concentrations in two half-cells with zero mean rate
and positive mass-action rate of the means. -/
theorem segregated_reactants_counterexample (k : ℝ) (hRate : 0 < k) :
    ∃ w a b : Fin 2 → ℝ, (∀ i, 0 ≤ w i ∧ 0 ≤ a i ∧ 0 ≤ b i) ∧ ∑ i, w i = 1 ∧
      cellMean w (fun i => k * (a i * b i)) = 0 ∧ 0 < k * (cellMean w a * cellMean w b) := by
  refine ⟨![1 / 2, 1 / 2], ![1, 0], ![0, 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [cellMean, Fin.sum_univ_two]
  · have h : cellMean ![1 / 2, 1 / 2] ![1, 0] * cellMean ![1 / 2, 1 / 2] ![0, 1] = 1 / 4 := by
      norm_num [cellMean, Fin.sum_univ_two]
    rw [h]
    positivity

/-- For `2A → P` with one molecule the number of ordered reactant pairs is zero while `x²` is
one. -/
theorem single_molecule_pair_counterexample (k : ℝ) (hRate : 0 < k) :
    k * ((1 : ℕ).descFactorial 2 : ℝ) = 0 ∧ 0 < k * ((1 : ℕ) : ℝ) ^ 2 := by
  constructor
  · simp [Nat.descFactorial]
  · simpa using hRate

/-- The combinatorial propensity differs from `k x²` by the relative amount `1/x`. -/
theorem pair_propensity_relative_error (k x : ℝ) (hRate : k ≠ 0) (hCount : x ≠ 0) :
    (k * x ^ 2 - k * (x * (x - 1))) / (k * x ^ 2) = 1 / x := by
  field_simp
  ring

end Coelestis.Kinetics
