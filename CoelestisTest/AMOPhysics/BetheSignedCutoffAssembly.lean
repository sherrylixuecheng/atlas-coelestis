import Coelestis.AMOPhysics.BetheSignedCutoffAssembly

/-! Known answers and a mixed-sign finite channel witness for AM-17. -/

open scoped BigOperators
open Filter Set

set_option autoImplicit false

namespace Coelestis.AMOPhysics

example : betheSignedCutoffChannel (-1) 4 (1 / 2) = -Real.log 3 := by
  rw [bethe_signed_cutoff_channel_exact (gap := -1) (cutoff := 4) (exclusion := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : Tendsto (betheSignedCutoffChannel (-1) 4) (nhdsWithin 0 (Ioi 0))
    (nhds (-Real.log 3)) := by
  have h := bethe_signed_cutoff_principal_value (gap := -1) (cutoff := 4)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

-- Weights are -1 and 2, so their sum is 1 and their effective gap is exactly 1.
example :
    let shift := (betheSignedCutoffChannel (-1) 4 (1 / 2) +
        2 * betheSignedCutoffChannel 1 4 (1 / 2) - Real.log 4) / (3 * Real.pi)
    0 ≤ shift ∧ shift ≤ 1 / (2 * Real.pi) := by
  let gap : Bool → ℝ := fun b => if b then 1 else -1
  let strength : Bool → ℝ := fun b => if b then 2 else 1
  have h := bethe_signed_cutoff_effective_gap_error gap strength 4 (1 / 2) (1 / 2) 1 1 1
    (by intro i; cases i <;> norm_num [gap])
    (by intro i; cases i <;> norm_num [strength]) (by norm_num)
    (by intro i; cases i <;> norm_num [gap]) (by norm_num)
    (by intro i; cases i <;> norm_num [gap]) (by norm_num)
    (by norm_num [Fintype.sum_bool, gap, strength])
    (by norm_num [Fintype.sum_bool, gap, strength])
  dsimp only at h ⊢
  norm_num [Fintype.sum_bool, gap, strength] at h
  convert h using 1 <;>
    (ring_nf; constructor <;> intro hBound <;> linarith only [hBound])

end Coelestis.AMOPhysics
