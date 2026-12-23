import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Product rule for the cross product on `ℝ³`

`hasDerivAt_cross`: if `a b : ℝ → Fin 3 → ℝ` have derivatives `a'` and `b'` at `t`, then
`s ↦ a s × b s` has derivative `a' × b t + a t × b'` at `t`. The proof checks each of the three
components with the scalar product rule.

Shared by proofs and statements (`ClassicalMechanics.TwoBodyReduction`, CM-49, and
`ClassicalMechanics.Kepler`, CM-01), so the statement tree uses this proved lemma instead
of a `sorry` mirror. The namespace stays `Coelestis.Shared` so callers are unchanged.
-/

set_option autoImplicit false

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
