import Coelestis.CondensedMatter.HeisenbergModel

/-!
# Tests for CD-01 · lowered ferromagnetic states

1. **The hypotheses can hold together**: the dimer edge set `{(0, 1)}` has no self-loop and
   `k = 1 ≤ N = 2`, so the eigenvector statement applies to the `S^z = 0` triplet member.
2. **Known answer**: two sites, `k = 1`: `‖S_tot⁻ |↑↑⟩‖² = 1! · 2 = 2` (amplitude `1` on `|↓↑⟩`
   and on `|↑↓⟩`).
3. **Known answer**: two sites, `k = 2`: `(S_tot⁻)² |↑↑⟩ = 2 |↓↓⟩`, amplitude `2! = 2`.
4. **Known answer**: three sites, `k = 2`: `‖(S_tot⁻)² |↑↑↑⟩‖² = 2! · 3 · 2 = 12`.
5. **Known answer**: two sites, `k = 3 > N`: the norm is `0`.
-/

namespace Coelestis.CondensedMatter.HeisenbergLoweringNormTest

open Coelestis.CondensedMatter Finset

/-- The dimer edge set `{(0, 1)}`. -/
private def dimer : Finset (Fin 2 × Fin 2) := {(0, 1)}

private theorem dimer_noLoop : ∀ e ∈ dimer, e.1 ≠ e.2 := by decide

/-- Test 1: the dimer triplet member `S_tot⁻ |↑↑⟩` is a nonzero eigenvector with energy `−1/4`. -/
example : (totalLowering ^ 1) (polarized (N := 2)) ≠ 0 ∧
    heisenberg 1 dimer ((totalLowering ^ 1) polarized) =
      ((-(1 * dimer.card / 4) : ℝ) : ℂ) • (totalLowering ^ 1) polarized :=
  heisenberg_lowering_pow_polarized_eigenvector 1 dimer dimer_noLoop (by norm_num)

/-- Test 2: `‖S_tot⁻ |↑↑⟩‖² = 2`. -/
example : ∑ s : Config 2, ‖(totalLowering ^ 1) (polarized (N := 2)) s‖ ^ 2 = 2 := by
  rw [totalLowering_pow_polarized_normSq]; norm_num [Nat.descFactorial]

/-- Test 3: `(S_tot⁻)² |↑↑⟩` has amplitude `2` on `|↓↓⟩`. -/
example : (totalLowering ^ 2) (polarized (N := 2)) ![1, 1] = 2 := by
  rw [totalLowering_pow_polarized_apply, if_pos (by decide)]; norm_num [Nat.factorial]

/-- Test 4: `‖(S_tot⁻)² |↑↑↑⟩‖² = 12`. -/
example : ∑ s : Config 3, ‖(totalLowering ^ 2) (polarized (N := 3)) s‖ ^ 2 = 12 := by
  rw [totalLowering_pow_polarized_normSq]; norm_num [Nat.descFactorial]

/-- Test 5: lowering two sites three times gives zero norm. -/
example : ∑ s : Config 2, ‖(totalLowering ^ 3) (polarized (N := 2)) s‖ ^ 2 = 0 := by
  rw [totalLowering_pow_polarized_normSq]; norm_num [Nat.descFactorial]

end Coelestis.CondensedMatter.HeisenbergLoweringNormTest
