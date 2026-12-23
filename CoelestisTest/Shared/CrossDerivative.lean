import CoelestisShared.CrossDerivative

/-! Shared · Tests for the product rule of the cross product on `ℝ³`.

Witness: `a s = s • e₁` (derivative `e₁`) and the constant `b s = e₂`
(derivative `0`) satisfy both differentiability hypotheses at every `t`; the
product rule then gives the derivative `e₁ × e₂ = e₃` of `s ↦ s • e₃`. -/

set_option autoImplicit false
open Matrix

namespace CoelestisTest.Shared

open Coelestis.Shared

/-- Non-vacuity: both hypotheses discharged for a linear and a constant curve. -/
example (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s • ![(1 : ℝ), 0, 0]) ⨯₃ ![(0 : ℝ), 1, 0])
      (((1 : ℝ) • ![(1 : ℝ), 0, 0]) ⨯₃ ![(0 : ℝ), 1, 0] +
        (t • ![(1 : ℝ), 0, 0]) ⨯₃ (0 : Fin 3 → ℝ)) t :=
  hasDerivAt_cross (a := fun s : ℝ => s • ![(1 : ℝ), 0, 0])
    (b := fun _ : ℝ => ![(0 : ℝ), 1, 0])
    ((hasDerivAt_id' t).smul_const _) (hasDerivAt_const t _)

/-- Known answer: the derivative given by the product rule is `e₃`. -/
example (t : ℝ) :
    ((1 : ℝ) • ![(1 : ℝ), 0, 0]) ⨯₃ ![(0 : ℝ), 1, 0] +
        (t • ![(1 : ℝ), 0, 0]) ⨯₃ (0 : Fin 3 → ℝ) = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Known answer: `e₁ × e₂ = e₃`. -/
example : ![(1 : ℝ), 0, 0] ⨯₃ ![(0 : ℝ), 1, 0] = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [cross_apply]

end CoelestisTest.Shared
