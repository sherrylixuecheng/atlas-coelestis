import Coelestis.DFT.GrandCanonicalVariational
import Mathlib.Tactic.NormNum

/-! # Grand canonical checks with two distinct number sectors. -/
namespace CoelestisTest.DFT

open Coelestis.DFT QM.Finite Matrix

private def twoSectorNumber : Matrix Bool Bool ℂ :=
  diagonal (fun b ↦ if b then 1 else 0)

private theorem twoSectorNumber_herm : twoSectorNumber.IsHermitian := by
  unfold twoSectorNumber
  apply isHermitian_diagonal_iff.mpr
  intro b
  cases b <;> simp

example (ρ : MState Bool) :
    freeEnergy (0 - (1 : ℂ) • twoSectorNumber) 1 ≤ grandTrial 0 twoSectorNumber 1 1 ρ :=
  (grand_variational 0 twoSectorNumber 1 isHermitian_zero twoSectorNumber_herm
    (by norm_num) ρ).1

example : Real.exp (-(1 : ℝ) * (0 - 1 * 1)) / Real.exp (-(1 : ℝ) * (0 - 1 * 0)) =
    Real.exp 1 := by norm_num

end CoelestisTest.DFT
