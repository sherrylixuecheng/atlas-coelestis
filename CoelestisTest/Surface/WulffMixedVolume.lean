import Coelestis.Surface.WulffMixedVolume

/-! # SF-09 · Wulff comparison for an explicit competitor and for the Wulff body

Witnesses: (1) a competitor of unit volume whose outer parallel volume is
`(1+t)³ + t`; it dominates the Brunn–Minkowski bound and has first variation `4`,
so the theorem gives `3 ≤ 4`; (2) the Wulff body itself, volume `2` and parallel
volume `2(1+t)³`, attains equality: Brunn–Minkowski holds with equality and the
perimeter is exactly `3 · 2 = 6`. The module defines nothing, so the known answer is
the equality case of the comparison.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Surface

-- Non-vacuity with a strictly larger competitor perimeter.
example : 3 * (1 : ℝ) ≤ 4 := by
  have h : HasDerivAt (fun t : ℝ => (1 + t) ^ 3 + t) 4 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3).add (hasDerivAt_id 0) using 1 <;>
      (first | rfl | norm_num)
  exact wulff_of_minkowski_volume_variation (fun t => (1 + t) ^ 3 + t) 1 4
    (by norm_num) (by norm_num) h.hasDerivWithinAt
    (fun t ht => by rw [one_mul]; exact le_add_of_nonneg_right ht.le)

-- Known answer: the Wulff body attains the bound, perimeter `3V` with `V = 2`.
example : 3 * (2 : ℝ) ≤ 6 := by
  have h : HasDerivAt (fun t : ℝ => 2 * (1 + t) ^ 3) 6 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3).const_mul 2 using 1 <;>
      (first | rfl | norm_num)
  exact wulff_of_minkowski_volume_variation (fun t => 2 * (1 + t) ^ 3) 2 6
    (by norm_num) (by norm_num) h.hasDerivWithinAt (fun _ _ => le_rfl)

end Coelestis.Surface
