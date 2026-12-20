import Coelestis.CriticalPhenomena.PlanarXYDiamondContraction
import Coelestis.CriticalPhenomena.XYDiamondHighTemperature

/-!
# A zero-coupling witness for planar XY diamond contraction

At zero coupling the boundary mass and all distinct-site correlations
vanish. The radius-two test satisfies the assumed cut inequality.
-/

set_option autoImplicit false

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

private theorem free_zero {x y : ℤ × ℤ} (hne : x ≠ y) :
    FreeXY.freeCorrelation 0 x y = 0 := by
  have hr : 0 < planarXYRadius x y := by
    by_contra! hz
    apply hne
    dsimp [planarXYRadius] at hz
    apply Prod.ext <;> omega
  have h := XYFourier.free_high_temperature_decay (β := 0) le_rfl x y
  rw [mul_zero, zero_pow hr.ne'] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

example :
    FreeXY.freeCorrelation 0 (0, 0) (3, 0) = 0 ∧
      ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ x y : ℤ × ℤ,
        FreeXY.freeCorrelation 0 x y ≤ A * Real.exp (-c * planarXYRadius x y) := by
  refine ⟨free_zero (by decide), ?_⟩
  have hMass : planarXYDiamondSum 2 1 0 < 1 := by
    have h := XYFourier.diamond_high_temperature_bound (β := 0) (n := 1) (m := 2)
      le_rfl (by norm_num) (by decide) (by decide)
    norm_num at h
    exact h.trans_lt zero_lt_one
  apply planarXY_exponential_of_diamond_cut (β := 0) (n := 1) (m := 2)
    le_rfl (by decide) (by decide) hMass
  intro x y hxy
  have hne : x ≠ y := by
    intro h
    subst y
    simp at hxy
  rw [free_zero hne]
  refine Finset.sum_nonneg fun z hz => ?_
  have hFree : 0 ≤ FreeXY.freeCorrelation 0 (x + z) y :=
    (FreeXY.freeCorrelation_bounds le_rfl le_rfl (x + z) y).1
  have hzBox := planarXYDiamond_subset_box (n := 1) (m := 2) (by decide) (by decide) hz
  have hneZ : (0, 0) ≠ z := by
    intro he
    have hr := (planarXYDiamond_mem (n := 1) (by decide) z).mp hz
    rw [← he] at hr
    norm_num at hr
  have hBoxOrigin : (0, 0) ∈ planarXYBox 2 := by simp [planarXYBox]
  have hZero := planarXY_zero_off_diagonal 2 (0, 0) z hBoxOrigin hzBox hneZ
  exact mul_nonneg (le_of_eq hZero.symm) hFree

end CoelestisTest.CriticalPhenomena
