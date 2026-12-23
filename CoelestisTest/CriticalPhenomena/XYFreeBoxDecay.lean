import Coelestis.CriticalPhenomena.XYFreeBoxDecay

/-!
# CP-22 · Tests for high-temperature decay of free planar XY correlations

* Non-vacuity: the free-limit bound at `β = 1/8` for a displacement of radius 3; the
  box bound at `β = 0`; the directional bound in the box of size 1 with the height
  function `t z = z.1`, which changes by at most one along every bond.
* Known answers: the bond axes are `(1, 0)` and `(0, 1)`; the charge of the pair
  `x = (0, 0)`, `y = (1, 0)` is `+1` at `x` and `-1` at `y`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.XYFourier

example : |FreeXY.freeCorrelation (1/8) (0,0) (3,-2)| ≤ 1/8 := by
  have h := free_high_temperature_decay (β := 1/8) (by norm_num) (0,0) (3,-2)
  norm_num [planarXYRadius] at h ⊢
  exact h

example : |planarXYCorrelation 1 0 (0,0) (1,0)| ≤ 0 := by
  have h := box_decay (n := 1) (x := (0,0)) (y := (1,0))
    (by norm_num [planarXYBox]) (by norm_num [planarXYBox]) (β := 0) le_rfl
  norm_num [planarXYRadius] at h
  simp [h]

/-- The directional bound with the horizontal coordinate as test height. -/
example : |planarXYCorrelation 1 (1/8) (0,0) (1,0)| ≤ 1/2 := by
  have h := box_direction (n := 1) (x := (0,0)) (y := (1,0))
    (by norm_num [planarXYBox]) (by norm_num [planarXYBox]) (1/8) (by norm_num)
    (fun z => z.1) (fun z b => by cases b <;> simp [axis])
  norm_num at h ⊢
  exact h

example : axis true = (1, 0) ∧ axis false = (0, 1) := ⟨rfl, rfl⟩

private theorem origin_mem : ((0, 0) : ℤ × ℤ) ∈ planarXYBox 1 := by norm_num [planarXYBox]

private theorem right_mem : ((1, 0) : ℤ × ℤ) ∈ planarXYBox 1 := by norm_num [planarXYBox]

example : charge 1 (0, 0) (1, 0) ⟨(0, 0), origin_mem⟩ = 1 := by simp [charge]

example : charge 1 (0, 0) (1, 0) ⟨(1, 0), right_mem⟩ = -1 := by simp [charge]

end Coelestis.CriticalPhenomena.XYFourier
