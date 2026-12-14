import Coelestis.MaterialsResponse.WeissMolecularField

/-!
# Tests for MR-04 · Weiss molecular field

1. **The hypotheses can hold together** (the statements are not vacuous): with `n = μ = k_B = 1`
   and `γ = 1` the Curie temperature is `T_c = 1`; at `T = 2 > T_c` a magnetization curve exists
   (so `curieWeiss_susceptibility` applies to a real function), and at `T = 1/2 < T_c` a non-zero
   spontaneous magnetization exists.
2. **Known answers**: `C = n μ² / k_B` gives `C = 18` for `n = 2`, `μ = 3`, `k_B = 1`, and
   `T_c = γ C = 3 · 2 = 6` for `n = 2`, `μ = 1`, `k_B = 1`, `γ = 3`; with `n = μ = k_B = γ = 1`
   and `T = 2` the susceptibility is `C / (T − T_c) = 1 / (2 − 1) = 1`; `M = 0` solves the
   zero-field equation at every temperature, and a negative `γ` never gives spontaneous order.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Known answer: `C = 2 · 3² / 1 = 18`. -/
example : curieConstant 2 3 1 = 18 := by norm_num [curieConstant]

/-- Known answer: `T_c = γ C = 3 · (2 · 1² / 1) = 6`. -/
example : weissCurieTemperature 2 1 1 3 = 6 := by
  norm_num [weissCurieTemperature, curieConstant]

/-- Known answer: `M = 0` solves the zero-field Weiss equation. -/
example (n μ kB γ T : ℝ) : WeissSelfConsistent n μ kB γ T 0 0 := by
  simp [WeissSelfConsistent]

/-- Test 1a: above `T_c` a magnetization curve exists (`n = μ = k_B = γ = 1`, `T = 2`). -/
example : ∃ M : ℝ → ℝ, ∀ B, WeissSelfConsistent 1 1 1 1 2 B (M B) :=
  (weiss_existsUnique_curve one_pos one_pos one_pos two_pos
    (by norm_num [weissCurieTemperature, curieConstant])).exists

/-- Known answer: for that curve the susceptibility is `C / (T − T_c) = 1`. -/
example : ∃ M : ℝ → ℝ, M 0 = 0 ∧ HasDerivAt M 1 0 := by
  obtain ⟨M, hM⟩ := (weiss_existsUnique_curve (n := 1) (μ := 1) (kB := 1) (γ := 1) (T := 2)
    one_pos one_pos one_pos two_pos (by norm_num [weissCurieTemperature, curieConstant])).exists
  have h := curieWeiss_susceptibility one_pos one_pos one_pos two_pos
    (by norm_num [weissCurieTemperature, curieConstant]) hM
  refine ⟨M, h.1, ?_⟩
  convert h.2 using 1
  norm_num [weissCurieTemperature, curieConstant]

/-- Test 1b: below `T_c = 1` (at `T = 1/2`) a non-zero spontaneous magnetization exists. -/
example : ∃ M, M ≠ 0 ∧ WeissSelfConsistent 1 1 1 1 (1 / 2) 0 M :=
  (weiss_spontaneous_iff one_pos one_pos one_pos (by norm_num)).2
    (by norm_num [weissCurieTemperature, curieConstant])

/-- Known answer: with a negative molecular-field constant (`γ = −1`) there is no spontaneous
magnetization at any `T > 0`. -/
example (T : ℝ) (hT : 0 < T) : ¬ ∃ M, M ≠ 0 ∧ WeissSelfConsistent 1 1 1 (-1) T 0 M := by
  rw [weiss_spontaneous_iff one_pos one_pos one_pos hT]
  norm_num [weissCurieTemperature, curieConstant]
  linarith

/-- Known answer: Curie law with `n = μ = k_B = 1`, `T = 2`: `χ = C / T = 1/2`. -/
example : HasDerivAt (fun B : ℝ => 1 * 1 * Real.tanh (1 * B / (1 * 2))) (1 / 2) 0 := by
  have h := (curie_law (n := 1) (μ := 1) (kB := 1) (T := 2)
    one_pos one_pos one_pos two_pos).2
  convert h using 1
  norm_num [curieConstant]

end Coelestis.MaterialsResponse.Test
