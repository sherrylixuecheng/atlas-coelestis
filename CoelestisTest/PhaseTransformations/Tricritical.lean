import Coelestis.PhaseTransformations.Tricritical

/-!
# Tests for PT-16 · Tricritical point of the sixth-order Landau expansion

1. **The hypotheses can hold together**: for `e = 1`, `c = −2` (first-order branch) a choice
   `η*(b)` of global minimizers exists for every `b`, so the discontinuity theorem is not vacuous;
   each regime (`c > 0`, `c = 0`, `c < 0` with `b` below, at and above `c²/(4e)`) has an instance.
2. **Known answer, coexistence**: `a = 0`, `e = 1`, `c = −2`, `b = c²/(4e) = 1`: the global minimizers
   are `0` and `±1` (`η² = −c/(2e) = 1`), and `F(1) = 1 − 2 + 1 = 0 = F(0)`.
3. **Known answer, second-order branch**: `e = 1`, `c = 1`, `b = −5`: `c² − 3be = 16`,
   `η₀² = (−1 + 4)/3 = 1`, so `η = 1` is a global minimizer and `η = 0` is not.
4. **Known answer, first-order branch below the transition**: `e = 1`, `c = −2`, `b = 0`:
   `η₀² = (2 + 2)/3 = 4/3 > 1 = −c/(2e)`.
5. **Known answer, tricritical point**: `e = 1`, `c = 0`, `b = −3`: `η₀ = (3/3)^{1/4} = 1`; with
   `b₀ = 3`, `T_c = 1`, `T = 0` the same value from the temperature form.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set Filter Topology

private theorem sqrt_sixteen : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]

private theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]

/-- Test 1: a selection of global minimizers exists for `e = 1`, `c = −2`, and the first-order
theorem applies to it. -/
example : ∃ ηstar : ℝ → ℝ, (∀ b, IsMinOn (sexticLandauFreeEnergy 0 b (-2) 1) univ (ηstar b)) ∧
    ¬ ContinuousAt ηstar ((-2 : ℝ) ^ 2 / (4 * 1)) := by
  choose ηstar hη using fun b => exists_isMinOn_sexticLandauFreeEnergy 0 b (-2) one_pos
  exact ⟨ηstar, hη, not_continuousAt_sextic_minimizer one_pos (by norm_num) ηstar hη⟩

/-- Test 1: the regime hypotheses are satisfiable. -/
example : ((-1 : ℝ) < 0 ∨ ((1 : ℝ) < 0 ∧ (-1 : ℝ) < 1 ^ 2 / (4 * 1))) ∧
    ((-2 : ℝ) < 0 ∧ (0 : ℝ) < (-2) ^ 2 / (4 * 1)) ∧ (-2 : ℝ) ^ 2 / (4 * 1) < 2 := by
  norm_num

/-- Test 2: the coexisting minimizers for `a = 0`, `e = 1`, `c = −2`, `b = 1`. -/
example : √(-(-2 : ℝ) / (2 * 1)) = 1 := by norm_num

example : sexticLandauFreeEnergy 0 1 (-2) 1 1 = 0 := by norm_num [sexticLandauFreeEnergy]

example : sexticLandauFreeEnergy 0 1 (-2) 1 0 = 0 := by norm_num [sexticLandauFreeEnergy]

example : IsMinOn (sexticLandauFreeEnergy 0 1 (-2) 1) univ 0 ∧
    IsMinOn (sexticLandauFreeEnergy 0 1 (-2) 1) univ 1 ∧
    IsMinOn (sexticLandauFreeEnergy 0 1 (-2) 1) univ (-1) := by
  have h := fun η => sexticLandauFreeEnergy_isMinOn_iff_of_eq (a := 0) (η := η) one_pos
    (show (-2 : ℝ) < 0 by norm_num)
  have hb : (-2 : ℝ) ^ 2 / (4 * 1) = 1 := by norm_num
  have hs : √(-(-2 : ℝ) / (2 * 1)) = 1 := by norm_num
  simp only [hb, hs] at h
  exact ⟨(h 0).mpr (Or.inl rfl), (h 1).mpr (Or.inr (Or.inl rfl)),
    (h (-1)).mpr (Or.inr (Or.inr rfl))⟩

/-- Test 2: `η = 1/2` is not a global minimizer at coexistence (`F(1/2) = 9/64 > 0`). -/
example : sexticLandauFreeEnergy 0 1 (-2) 1 (1 / 2) = 9 / 64 := by
  norm_num [sexticLandauFreeEnergy]

/-- Test 2 (above the transition): for `b = 2 > 1` only `η = 0`. -/
example : IsMinOn (sexticLandauFreeEnergy 0 2 (-2) 1) univ 0 :=
  (sexticLandauFreeEnergy_isMinOn_iff_of_gt one_pos (by norm_num)).mpr rfl

/-- Test 3: `η₀² = 1` for `e = 1`, `c = 1`, `b = −5`. -/
private theorem orderParameterSq_test : sexticOrderParameterSq (-5) 1 1 = 1 := by
  unfold sexticOrderParameterSq
  norm_num [sqrt_sixteen]

example : sexticOrderParameter (-5) 1 1 = 1 := by
  rw [sexticOrderParameter, orderParameterSq_test, sqrt_one]

example : IsMinOn (sexticLandauFreeEnergy 0 (-5) 1 1) univ 1 := by
  have h := sexticOrderParameter_isMinOn (a := 0) one_pos zero_le_one (-5 : ℝ)
  rwa [sexticOrderParameter, orderParameterSq_test, sqrt_one] at h

example : sexticLandauFreeEnergy 0 (-5) 1 1 1 = -3 := by norm_num [sexticLandauFreeEnergy]

example : ¬ IsMinOn (sexticLandauFreeEnergy 0 (-5) 1 1) univ 0 := by
  intro h
  have := h (mem_univ (1 : ℝ))
  simp only [mem_ofPred_eq] at this
  norm_num [sexticLandauFreeEnergy] at this

/-- Test 3: for `c = 1 ≥ 0`, `b = 2 ≥ 0`, only `η = 0`. -/
example : IsMinOn (sexticLandauFreeEnergy 0 2 1 1) univ 0 :=
  (sexticLandauFreeEnergy_isMinOn_iff_of_nonneg one_pos (by norm_num) zero_le_one).mpr rfl

/-- Test 4: `η₀² = 4/3` for `e = 1`, `c = −2`, `b = 0`, above `−c/(2e) = 1`. -/
example : sexticOrderParameterSq 0 (-2) 1 = 4 / 3 := by
  unfold sexticOrderParameterSq
  norm_num [sqrt_four]

example (η : ℝ) (h : IsMinOn (sexticLandauFreeEnergy 0 0 (-2) 1) univ η) : 1 < η ^ 2 := by
  have := sexticLandauFreeEnergy_isMinOn_sq_gt one_pos (by norm_num) (by norm_num) h
  have hc : -(-2 : ℝ) / (2 * 1) = 1 := by norm_num
  rwa [hc] at this

/-- Test 5: tricritical order parameter `(3/3)^{1/4} = 1` for `e = 1`, `b = −3`. -/
example : sexticOrderParameter (-3) 0 1 = 1 := by
  rw [sexticOrderParameter_tricritical one_pos (by norm_num)]
  norm_num

example : sexticOrderParameter (3 * (0 - 1)) 0 1 = 1 := by
  rw [sexticOrderParameter_tricritical_temp one_pos (by norm_num) (by norm_num)]
  norm_num

end Coelestis.PhaseTransformations.Test
