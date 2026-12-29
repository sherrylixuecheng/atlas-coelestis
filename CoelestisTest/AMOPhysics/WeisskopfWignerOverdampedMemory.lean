import Coelestis.AMOPhysics.WeisskopfWignerOverdampedMemory

/-!
# AM-07 tests · Distinct decay rates one and two

The explicit trajectory has nonzero amplitude and lag at `log 2`;
its initial amplitude and lag are one and zero.
-/

set_option autoImplicit false

namespace CoelestisTest.AMOPhysics

open Coelestis.AMOPhysics

private theorem exp_neg_log_two : Real.exp (-(1 : ℝ) * Real.log 2) = 1 / 2 := by
  rw [show -(1 : ℝ) * Real.log 2 = -Real.log 2 by ring,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private theorem exp_neg_two_log_two : Real.exp (-(2 : ℝ) * Real.log 2) = 1 / 4 := by
  rw [show -(2 : ℝ) * Real.log 2 = -Real.log 2 + -Real.log 2 by ring, Real.exp_add,
    ← show -(1 : ℝ) * Real.log 2 = -Real.log 2 by ring, exp_neg_log_two]
  norm_num

example : weisskopfWignerOverdampedAmplitude 1 2 (Real.log 2) = 3 / 4 ∧
    weisskopfWignerOverdampedLag 1 2 (Real.log 2) = 3 / 4 := by
  simp only [weisskopfWignerOverdampedAmplitude, weisskopfWignerOverdampedLag,
    exp_neg_log_two, exp_neg_two_log_two]
  norm_num

example : weisskopfWignerOverdampedAmplitude 1 2 0 = 1 ∧
    weisskopfWignerOverdampedLag 1 2 0 = 0 ∧
    weisskopfWignerOverdampedAmplitude 1 2 (Real.log 2) <
      weisskopfWignerOverdampedAmplitude 1 2 0 := by
  have hSolves := weisskopfWigner_overdamped_solves 1 2 (by norm_num) (by norm_num)
  refine ⟨hSolves.1, hSolves.2.1, ?_⟩
  have hTime : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hStart : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hLater : Real.log 2 ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hTime.le
  exact (weisskopfWigner_overdamped_positive_decreasing 1 2 (by norm_num) (by norm_num)).2
    hStart hLater hTime

end CoelestisTest.AMOPhysics
