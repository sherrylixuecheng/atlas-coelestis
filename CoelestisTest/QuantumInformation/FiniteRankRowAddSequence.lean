import Coelestis.QuantumInformation.FiniteRankRowAddSequence

/-! Tests for finite sequences of elementary row additions (QI-125). -/

set_option autoImplicit false
namespace Coelestis.QuantumInformation.FiniteRankRowAddSequenceTest

open Coelestis.QuantumInformation

/-- The standard basis rows `e₀ = (1,0)`, `e₁ = (0,1)` of `ℚ²`. -/
def rows : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![0, 1]]

/-- Add `3 · row 0` to row 1, then `-2 · row 1` to row 0. -/
def ops : List (RowAddOp ℚ 2) :=
  [ { source := 0, target := 1, coefficient := 3, distinct := by decide },
    { source := 1, target := 0, coefficient := -2, distinct := by decide } ]

lemma rows_eq_basis : rows = fun i => Pi.basisFun ℚ (Fin 2) i := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rows]

lemma rows_linearIndependent : LinearIndependent ℚ rows := by
  rw [rows_eq_basis]
  exact (Pi.basisFun ℚ (Fin 2)).linearIndependent

/-- Known answer: the sequence turns the identity rows into `(-5,-2)` and `(3,1)`. -/
lemma ops_apply : applyRowAddSequence ops rows = ![![-5, -2], ![3, 1]] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [applyRowAddSequence, applyRowAddOp, rowAdd, ops, rows]

/-- Witness: the standard basis is independent and both operations have distinct
source and target, so the transformed rows are independent. -/
example : LinearIndependent ℚ (applyRowAddSequence ops rows) :=
  rowAddSequence_linearIndependent ops rows_linearIndependent

/-- Consequence checked through the known answer: `(-5,-2)` and `(3,1)` are
linearly independent over `ℚ`. -/
example : LinearIndependent ℚ (![![-5, -2], ![3, 1]] : Fin 2 → Fin 2 → ℚ) := by
  rw [← ops_apply]
  exact rowAddSequence_linearIndependent ops rows_linearIndependent

end Coelestis.QuantumInformation.FiniteRankRowAddSequenceTest
