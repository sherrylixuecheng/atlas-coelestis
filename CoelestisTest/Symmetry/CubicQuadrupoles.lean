import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Coelestis.Symmetry.CubicQuadrupoles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # An axis exchange keeps an explicit traceless diagonal quadrupole traceless. -/
namespace CoelestisTest.Symmetry

open Coelestis.Symmetry Matrix

private def Q : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![2,-1,-1]
private def p : Equiv.Perm (Fin 3) := Equiv.swap 0 1

example : (∑ i, cubicQuadrupole p (fun _ ↦ -1) Q i i) = 0 := by
  rw [(cubic_quadrupole_invariants p (fun _ ↦ -1) (by norm_num) Q
    (by simp [Matrix.IsSymm, Q])).2.1]
  norm_num [Q, Fin.sum_univ_three]

example : cubicQuadrupole p (fun _ ↦ -1) Q 0 0 = -1 := by
  norm_num [cubicQuadrupole, p, Q, Equiv.swap_apply_left]

end CoelestisTest.Symmetry
