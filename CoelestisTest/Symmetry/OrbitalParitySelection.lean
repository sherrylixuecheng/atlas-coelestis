import Mathlib.Data.Fin.VecNotation
import Coelestis.Symmetry.OrbitalParitySelection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two opposite symmetry characters remain uncoupled for a nonzero path. -/
namespace CoelestisTest.Symmetry

open Matrix Coelestis.Symmetry

private def S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,-1]

example (t : ℝ) : (![1,0] : Fin 2 → ℝ) ⬝ᵥ ((t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![0,1]) = 0 := by
  apply orbital_parity_decoupling S (fun r : ℝ ↦ r • 1) _ _ _ _ t
  · simp [S, diagonal_transpose]
  · ext i
    fin_cases i <;> simp [S, mulVec_diagonal]
  · ext i
    fin_cases i <;> simp [S, Pi.neg_apply, mulVec_diagonal]
  · intro r
    exact (Commute.one_right S).smul_right r

end CoelestisTest.Symmetry
