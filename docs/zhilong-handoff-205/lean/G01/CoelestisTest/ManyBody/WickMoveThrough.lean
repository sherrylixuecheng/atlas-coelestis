import Coelestis.ManyBody.WickMoveThrough
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MB-04: one mode, word `a† a a†`; three letters and alternating signs. -/

set_option autoImplicit false

namespace CoelestisTest.ManyBody

open Coelestis.ManyBody Matrix

private def a : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
private def aDag : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- Anticommutator with `a`: `{a, a†} = 1` and `{a, a} = 0`. -/
private def contraction (x : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  a * x + x * a

private theorem comm (x : Matrix (Fin 2) (Fin 2) ℤ) :
    a * x = contraction x + (-1 : ℤ) • (x * a) := by
  simp [contraction]

example : contraction aDag = 1 ∧ contraction a = 0 := by decide

example : a * [aDag, a, aDag].prod =
    wordContraction (-1) contraction [aDag, a, aDag] +
      (-1 : ℤ) ^ 3 • ([aDag, a, aDag].prod * a) :=
  mul_word_eq_contraction_add (-1) contraction a _ fun x _ => comm x

/-- The word `a a† a a†` equals `a a†`, the projection on the empty state. -/
example : a * [aDag, a, aDag].prod = !![1, 0; 0, 0] := by decide

end CoelestisTest.ManyBody
