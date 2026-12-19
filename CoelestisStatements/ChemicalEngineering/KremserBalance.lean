import ChemPaperLib.ChemicalEngineering.Separations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# CE-15 · Kremser absorption from finite countercurrent stage balances

For constant gas and solvent flows with a dilute linear equilibrium law,
the absorption factor `A` multiplies adjacent gas-concentration increments
in the ideal-stage balances. The fictitious equilibrium gas concentration
with the entering solute-free solvent is zero. Summing the increments
from the clean-solvent boundary gives the Kremser recovery, including the
equal-factor case. The model assumes equilibrium stages and constant flows.
-/
namespace Coelestis.ChemicalEngineering

open Finset

/-- Successive stage increments form a geometric progression, fixing the
full concentration profile relative to the solvent boundary. -/
theorem kremser_stage_profile (N : ℕ) (A : ℝ) (y : ℕ → ℝ)
    (hStage : ∀ j < N, y (j + 2) - y (j + 1) = A * (y (j + 1) - y j)) :
    ∀ j ≤ N + 1, y j = y 0 + (y 1 - y 0) * ∑ k ∈ range j, A ^ k := by
  sorry

/-- From the ideal-stage balances and a solute-free entering solvent, the
recovery is the imported Kremser formula for positive absorption factor. -/
theorem kremser_recovery_from_balances (N : ℕ) {A : ℝ} (hA : 0 < A) (y : ℕ → ℝ)
    (hStage : ∀ j < N, y (j + 2) - y (j + 1) = A * (y (j + 1) - y j))
    (hFresh : y 0 = 0) (hFeed : y (N + 1) ≠ 0) :
    1 - y 1 / y (N + 1) = ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery A N ∧
    (A = 1 → 1 - y 1 / y (N + 1) = (N : ℝ) / (N + 1)) := by
  sorry

end Coelestis.ChemicalEngineering
