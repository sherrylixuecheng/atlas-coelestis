import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A finite spatial isotropy test for the FLRW metric block (AC-23)

In an adapted tetrad, two spatial half-turns eliminate mixed and
off-diagonal spatial entries. The cyclic spatial rotation equalizes
the three spatial diagonal entries. The argument uses finite rotations,
not infinitesimal Killing fields.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

open Matrix

/-- Two half-turns and a cyclic rotation force the pointwise FLRW metric block shape. -/
theorem finite_rotation_metric_isotropy (g : Matrix (Fin 4) (Fin 4) ℝ)
    (hRx : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 1, -1, -1]; D * g * D = g)
    (hRy : let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, 1, -1]; D * g * D = g)
    (hCycle : ∀ i j : Fin 4, g (![0, 2, 3, 1] i) (![0, 2, 3, 1] j) = g i j) :
    g = diagonal ![g 0 0, g 1 1, g 1 1, g 1 1] := by
  have hx (i j : Fin 4) : (![1, 1, -1, -1] i : ℝ) * g i j *
      (![1, 1, -1, -1] j : ℝ) = g i j := by
    have h := congrFun (congrFun hRx i) j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using h
  have hy (i j : Fin 4) : (![1, -1, 1, -1] i : ℝ) * g i j *
      (![1, -1, 1, -1] j : ℝ) = g i j := by
    have h := congrFun (congrFun hRy i) j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using h
  have h₂ := hCycle 1 1
  have h₃ := hCycle 2 2
  ext i j
  have hxi := hx i j
  have hyi := hy i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply] at hxi hyi h₂ h₃ ⊢ <;> linarith

end Coelestis.Astrophysics
