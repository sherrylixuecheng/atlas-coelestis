import Coelestis.Symmetry.DihedralCrystalFieldBranching

/-!
# Tests for d-orbital branching in D₄ and D₃ (SY-12 extension)

1. **Non-vacuity / consistency.** The headline branching statements have no hypotheses; the
   test uses them to recover the dimension `5 = 1 + 1 + 1 + 2` of the `d` shell from the identity
   class of `D₄`, and `5 = 1 + 2 · 2` for `D₃`.
2. **Known answers.** The sine-ratio character is the dimension `2l + 1` at `θ = 0` for any `l`;
   `l = 0` is the trivial character at a generic angle; the `E` irreducible of `D₄` has norm one.
-/

namespace Coelestis.Symmetry.Test

open Coelestis.Symmetry Real

/-- Test 1a: the identity class of `D₄` recovers the dimension of the `d` shell. -/
example : sineRotationCharacter 2 D4Class.e.angle = 5 := by
  rw [d4_d_orbital_branching.1 D4Class.e]
  norm_num [d4Character]

/-- Test 1b: the identity class of `D₃` recovers the dimension of the `d` shell. -/
example : sineRotationCharacter 2 D3Class.e.angle = 5 := by
  rw [d3_d_orbital_branching.1 D3Class.e]
  norm_num [d3Character]

/-- Test 2a: at `θ = 0` the character is the dimension `2l + 1`. -/
example (l : ℕ) : sineRotationCharacter l 0 = 2 * (l : ℝ) + 1 := by
  have h0 : Real.sin ((0 : ℝ) / 2) = 0 := by simp
  rw [sineRotationCharacter, if_pos h0]

/-- Test 2b: for `l = 0` the sine ratio is the trivial character `1` at `θ = π`. -/
example : sineRotationCharacter 0 π = 1 := by
  have hne : Real.sin (π / 2) ≠ 0 := by
    rw [Real.sin_pi_div_two]
    exact one_ne_zero
  rw [sineRotationCharacter, if_neg hne]
  norm_num

/-- Test 2c: the two-dimensional irreducible `E` of `D₄` has unit norm. -/
example : d4Inner D4Irrep.E D4Irrep.E = 1 := by
  simp [d4Character_orthonormal]

end Coelestis.Symmetry.Test
