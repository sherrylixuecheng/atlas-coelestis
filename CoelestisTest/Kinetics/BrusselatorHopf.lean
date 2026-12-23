import Coelestis.Kinetics.BrusselatorHopf

/-!
# Tests for the linear Hopf condition of the Brusselator

1. **Known answer**: for `A = 1`, `B = 2` the field vanishes at `(1, 2)`, computed directly from
   the definition.
2. **Known answer**: the field at a non-fixed point, `F_{1,2}(0, 0) = (1, 0)`.
3. **Known answer**: for `A = 1`, `B = 3` the Jacobian has trace `1` and determinant `1`, read off
   the matrix entries.
4. **Non-vacuity**: `A = 1`, `B = 2 = 1 + A²` satisfies `hA` and `hDisc` together (discriminant
   `0 < 4`), and at this critical value `i` is an eigenvalue.
5. **Non-vacuity**: `A = 1`, `B = 2` satisfies both hypotheses of the positivity lemma.
-/

namespace Coelestis.Kinetics.Test

open Coelestis.Kinetics

open scoped Matrix

/-- Test 1. -/
example : brusselatorField 1 2 (1, 2) = 0 := by
  refine Prod.ext ?_ ?_ <;> norm_num [brusselatorField]

/-- Test 2. -/
example : brusselatorField 1 2 (0, 0) = (1, 0) := by
  refine Prod.ext ?_ ?_ <;> norm_num [brusselatorField]

/-- Test 3. -/
example : (brusselatorJac 1 3) 0 0 + (brusselatorJac 1 3) 1 1 = 1 ∧
    (brusselatorJac 1 3) 0 0 * (brusselatorJac 1 3) 1 1 -
      (brusselatorJac 1 3) 0 1 * (brusselatorJac 1 3) 1 0 = 1 := by
  constructor <;> norm_num [brusselatorJac]

/-- Test 4. -/
example : (1 : ℝ) ≠ 0 ∧ ((2 : ℝ) - 1 - 1 ^ 2) ^ 2 < 4 * 1 ^ 2 ∧
    Polynomial.aeval Complex.I (brusselatorJac 1 (1 + 1 ^ 2)).charpoly = 0 := by
  refine ⟨one_ne_zero, by norm_num, ?_⟩
  rw [brusselator_critical_eigenvalues]
  left
  simp

/-- Test 5. -/
example : 0 < (1 : ℝ) ∧ 0 < (2 : ℝ) / 1 :=
  brusselator_fixedPoint_pos 1 2 one_pos two_pos

end Coelestis.Kinetics.Test
