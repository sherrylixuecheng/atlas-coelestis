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
  have hDiff : ∀ j ≤ N, y (j + 1) - y j = A ^ j * (y 1 - y 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [hStage j (by omega), ih (by omega), pow_succ]
      ring
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    rw [sum_range_succ]
    have hPrev := ih (by omega)
    have hNext := hDiff j (by omega)
    calc
      y (j + 1) = y j + (y (j + 1) - y j) := by ring
      _ = _ := by rw [hNext, hPrev]; ring

/-- From the ideal-stage balances and a solute-free entering solvent, the
recovery is the imported Kremser formula for positive absorption factor. -/
theorem kremser_recovery_from_balances (N : ℕ) {A : ℝ} (hA : 0 < A) (y : ℕ → ℝ)
    (hStage : ∀ j < N, y (j + 2) - y (j + 1) = A * (y (j + 1) - y j))
    (hFresh : y 0 = 0) (hFeed : y (N + 1) ≠ 0) :
    1 - y 1 / y (N + 1) = ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery A N ∧
    (A = 1 → 1 - y 1 / y (N + 1) = (N : ℝ) / (N + 1)) := by
  have hProfile := kremser_stage_profile N A y hStage (N + 1) le_rfl
  rw [hFresh, zero_add, sub_zero] at hProfile
  have hSum : (∑ k ∈ range (N + 1), A ^ k) ≠ 0 := fun h ↦ hFeed (by simp [hProfile, h])
  have hy : y 1 ≠ 0 := fun h ↦ hFeed (by simp [hProfile, h])
  have hRecovery : 1 - y 1 / y (N + 1) =
      ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery A N := by
    rw [ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery_eq_one_sub_inv_sum hA,
      hProfile]
    field_simp
  refine ⟨hRecovery, ?_⟩
  intro h
  rw [hRecovery]
  simp [ChemPaperLib.ChemicalEngineering.Separations.kremserRecovery, h]

end Coelestis.ChemicalEngineering
