import Coelestis.Elasticity.EulerBuckling

/-!
# Tests for EA-41 · Euler buckling of a pinned column

1. **Definition, known answer**: the straight column `w = 0` is a deflection under every load.
2. **The hypotheses can hold together**: `E = I = L = 1`, `P = π²`: `w = sin(π x)` is a nonzero
   deflection (first Euler mode).
3. **Known answer**: with `E = I = L = 1` the second Euler load `4 π²` also admits buckling.
4. **Known answer**: with `E = I = L = 1` the load `π² / 2`, below the critical load, admits only
   the trivial deflection.
5. **Known answer**: for `E = I = L = 1` the critical load is `π²`.
-/

namespace Coelestis.Elasticity.EulerBucklingTest

open Coelestis.Elasticity Real

private theorem straight_column (E I L P : ℝ) : IsPinnedColumnDeflection E I L P (fun _ => 0) := by
  unfold IsPinnedColumnDeflection
  refine ⟨differentiable_const 0, ?_, ?_, rfl, rfl⟩
  · simp
  · intro x
    simp

private theorem first_mode_witness :
    IsPinnedColumnDeflection 1 1 1 (π ^ 2) (fun x => Real.sin (π * x)) := by
  have h := pinnedColumn_mode_isDeflection (E := 1) (I := 1) one_pos 1 1
  simpa using h

private theorem first_mode_ne_zero : (fun x => Real.sin (π * x)) ≠ 0 := by
  have h := pinnedColumn_mode_ne_zero one_pos le_rfl (one_ne_zero : (1 : ℝ) ≠ 0)
  simpa using h

private theorem second_load_buckles :
    ∃ w : ℝ → ℝ, IsPinnedColumnDeflection 1 1 1 (4 * π ^ 2) w ∧ w ≠ 0 :=
  (pinnedColumn_nontrivial_iff one_pos one_pos one_pos (by positivity)).2
    ⟨2, by norm_num, by norm_num⟩

private theorem half_critical_trivial :
    ¬ ∃ w : ℝ → ℝ, IsPinnedColumnDeflection 1 1 1 (π ^ 2 / 2) w ∧ w ≠ 0 := by
  rw [pinnedColumn_nontrivial_iff one_pos one_pos one_pos (by positivity)]
  rintro ⟨n, hn, h⟩
  have hpi2 : 0 < π ^ 2 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h' : π ^ 2 / 2 = (n : ℝ) ^ 2 * π ^ 2 := by rw [h]; ring
  nlinarith [mul_le_mul_of_nonneg_right hn2 hpi2.le]

private theorem critical_load_unit :
    IsLeast {P : ℝ | 0 < P ∧ ∃ w : ℝ → ℝ, IsPinnedColumnDeflection 1 1 1 P w ∧ w ≠ 0}
      (π ^ 2) := by
  have h := euler_critical_load (E := 1) (I := 1) (L := 1) one_pos one_pos one_pos
  rwa [show π ^ 2 * 1 * 1 / 1 ^ 2 = π ^ 2 by ring] at h

end Coelestis.Elasticity.EulerBucklingTest
