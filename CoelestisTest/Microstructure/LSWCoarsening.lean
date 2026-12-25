import Coelestis.Microstructure.LSWCoarsening

/-!
# Tests for MK-10 · LSW coarsening

1. **The hypotheses can hold together** (the statements are not vacuous): `A = 1`, `r* = 1`, `r = 2`
   satisfy every positivity hypothesis of the growth law and of the fastest-growth theorem; with
   `K = 1`, `r̄₀ = 1`, the explicit radius `lswMeanRadius 1 1` is continuous, nonnegative on `[0, 1]`
   and solves `d(r̄³)/dt = 1` on `(0, 1)`, so the cube law and the uniqueness theorem apply to it.
2. **Known answers**: with `A = 8`, `r* = 1` the rate at `r = 2` is `(8/2)(1 − 1/2) = 2 = A/(4 r*²)`,
   at `r = 4` it is `(8/4)(1 − 1/4) = 3/2`, at `r = 1/2` it is `16 (1 − 2) = −16`; with `K = 9`,
   `r̄₀ = 1` the cube-law radius at `t = 7` is `(1 + 63)^(1/3) = 4`.
-/

namespace Coelestis.Microstructure.Test.LSW

open Real Set Coelestis.Microstructure

/-- Witness for the growth law: a particle with `r = 2 > r* = 1` grows. -/
example : 0 < lswGrowthRate 1 1 2 :=
  (lswGrowthRate_pos_iff one_pos one_pos two_pos).mpr one_lt_two

/-- Witness for the fastest-growth theorem: `r = 2 = 2 r*` attains the maximum. -/
example : lswGrowthRate 1 1 2 = lswGrowthRate 1 1 (2 * 1) :=
  (lswGrowthRate_eq_max_iff one_pos one_pos two_pos).mpr (by norm_num)

/-- Witness: the explicit solution for `K = r̄₀ = 1` fulfils all hypotheses of the cube law on
`[0, 1]`, which then returns `r̄(t)³ = 1 + t`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, lswMeanRadius 1 1 t ^ 3 = 1 ^ 3 + 1 * t := by
  refine lsw_cube_law (lswMeanRadius 1 1) ?_ ?_ ?_
  · intro t _
    unfold lswMeanRadius
    exact ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by norm_num))).continuousWithinAt
  · exact fun t ht => lswMeanRadius_hasDerivAt (by nlinarith [ht.1])
  · simp [lswMeanRadius]

/-- Witness for uniqueness: the same solution is nonnegative and recovered as `lswMeanRadius`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1, lswMeanRadius 1 1 t = lswMeanRadius 1 1 t := by
  refine lsw_mean_radius_eq (lswMeanRadius 1 1) ?_ ?_ ?_ ?_
  · intro t _
    unfold lswMeanRadius
    exact ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ => Or.inr (by norm_num))).continuousWithinAt
  · exact fun t _ => Real.rpow_nonneg (by nlinarith [‹t ∈ Icc (0 : ℝ) 1›.1]) _
  · exact fun t ht => lswMeanRadius_hasDerivAt (by nlinarith [ht.1])
  · simp [lswMeanRadius]

/-- Known answer: `A = 8`, `r* = 1`, `r = 2` gives rate `2`, equal to `A / (4 r*²)`. -/
example : lswGrowthRate 8 1 2 = 2 := by norm_num [lswGrowthRate]
example : lswGrowthRate 8 1 (2 * 1) = 8 / (4 * 1 ^ 2) :=
  (lswGrowthRate_le_max (by norm_num) one_ne_zero two_ne_zero).2

/-- Known answer: rates at `r = 4` (growing) and `r = 1/2` (shrinking). -/
example : lswGrowthRate 8 1 4 = 3 / 2 := by norm_num [lswGrowthRate]
example : lswGrowthRate 8 1 (1 / 2) = -16 := by norm_num [lswGrowthRate]

/-- Known answer: `r̄(7)³ = 1 + 9 · 7 = 64`, so `r̄(7) = 4` for `K = 9`, `r̄₀ = 1`. -/
example : lswMeanRadius 9 1 7 ^ 3 = 64 := by
  rw [lswMeanRadius_cube (by norm_num)]; norm_num
example : lswMeanRadius 9 1 7 = 4 := by
  have h : lswMeanRadius 9 1 7 ^ 3 = 4 ^ 3 := by rw [lswMeanRadius_cube (by norm_num)]; norm_num
  exact (pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) three_ne_zero).mp h

end Coelestis.Microstructure.Test.LSW

/-!
Tests for `MK10LSWSelection` (MK-10).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Known answer: the LSW reduced velocity vanishes at `γ = 9/4`, `ρ = 3/2`. -/
example : lswReducedVelocity (9 / 4) (3 / 2) = 0 := by
  norm_num [lswReducedVelocity]

/-- Known answer: `p₁(1) = 1`. -/
example : lswSelectionCubic 1 1 = 1 := by
  norm_num [lswSelectionCubic]

/-- Non-vacuity of the selection hypothesis: `A = 9`, `K = 4`. -/
example : ∃ ρ : ℝ, 0 < ρ ∧ lswSelectionCubic (9 / 4) ρ = 0 ∧
    deriv (lswSelectionCubic (9 / 4)) ρ = 0 :=
  ⟨3 / 2, by norm_num, (lsw_selection_double_root_iff (by norm_num)).2 ⟨rfl, rfl⟩⟩

/-- The selection condition fails for `γ = 1`. -/
example : ¬ ∃ ρ : ℝ, 0 < ρ ∧ lswSelectionCubic 1 ρ = 0 ∧
    deriv (lswSelectionCubic 1) ρ = 0 := by
  rintro ⟨ρ, hρ, hp, hd⟩
  have h := ((lsw_selection_double_root_iff hρ).1 ⟨hp, hd⟩).1
  norm_num at h

/-- Non-vacuity and known answer for the reduced dynamics: `r(s) = s + 1`,
`r*(s) = s`, `A = 4`, `K = 3` at `t = 1`, where `d((s+1)/s)/ds = −1`. -/
example : HasDerivAt (fun s : ℝ => (s + 1) / s) (-1) 1 := by
  have hGrowth : HasDerivAt (fun s : ℝ => s + 1) (lswGrowthRate 4 1 (1 + 1)) 1 := by
    rw [show lswGrowthRate 4 1 (1 + 1) = (1 : ℝ) by norm_num [lswGrowthRate]]
    exact (hasDerivAt_id' 1).add_const 1
  have hCritical : HasDerivAt (fun s : ℝ => s) (3 / (3 * 1 ^ 2)) 1 := by
    rw [show (3 : ℝ) / (3 * 1 ^ 2) = 1 by norm_num]
    exact hasDerivAt_id' 1
  have h := lsw_reduced_radius_hasDerivAt (A := 4) (K := 3) (t := 1)
    (fun s : ℝ => s + 1) (fun s => s) (by norm_num) (by norm_num) (by norm_num)
    hGrowth hCritical
  convert h using 1
  norm_num [lswReducedVelocity]

end Coelestis.Microstructure
