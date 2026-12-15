import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Matrix

namespace Coelestis.Shared

theorem hasDerivAt_cross {a b : ℝ → Fin 3 → ℝ} {a' b' : Fin 3 → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => a s ⨯₃ b s) (a' ⨯₃ b t + a t ⨯₃ b') t := by
  rw [hasDerivAt_pi] at ha hb ⊢
  intro i
  fin_cases i
  · refine (((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))).congr_deriv ?_
    simp [cross_apply]; ring


end Coelestis.Shared
