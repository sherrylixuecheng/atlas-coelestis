import Coelestis.Microstructure.CurvatureDrivenMotion

/-!
# Tests for MK-09 · Curvature-driven interface motion

1. **The hypotheses can hold together** (the statements are not vacuous): for `k = 1`,
   `M = γ = R₀ = 1` the vanishing time is `1/2`; on `[0, 1/4]` the explicit radius is continuous,
   positive and solves the law, so the shrinkage law, uniqueness and finite-lifetime theorems
   apply to it. The same holds for a sphere (`k = 2`).
2. **Known answers**: a circle with `M = 1`, `γ = 2`, `R₀ = 5` has `t_v = 25/4` and radius
   `√(25 − 4·4) = 3` at `t = 4`; a sphere with `M = γ = 1`, `R₀ = 2` has `t_v = 1`; the speed
   of a sphere of radius `R = 4` with `M = 3`, `γ = 2` is `M γ · 2/R = 3`.
-/

namespace Coelestis.Microstructure.Test.CDM

open Real Set Coelestis.Microstructure

private lemma t_lt_circle {t : ℝ} (ht : t ≤ 1 / 4) : t < vanishingTime 1 1 1 1 := by
  rw [circle_vanishingTime]; norm_num; linarith

/-- Witness: the explicit circular solution with `M = γ = R₀ = 1` fulfils every hypothesis of the
shrinkage law on `[0, 1/4]`, which returns `R(t)² − 1 = −2t`. -/
example : ∀ t ∈ Icc (0 : ℝ) (1 / 4),
    shrinkingRadius 1 1 1 1 t ^ 2 - 1 ^ 2 = -(2 * (1 : ℕ) * 1 * 1 * t) := by
  refine radius_sq_linear (shrinkingRadius 1 1 1 1) ?_ ?_ ?_ ?_
  · exact fun _ ht => (shrinkingRadius_hasDerivAt one_pos one_pos one_pos (t_lt_circle ht.2))
      |>.continuousAt.continuousWithinAt
  · exact fun _ ht => shrinkingRadius_pos one_pos one_pos one_pos (t_lt_circle ht.2.le)
  · exact fun _ ht => shrinkingRadius_hasDerivAt one_pos one_pos one_pos (t_lt_circle ht.2.le)
  · exact shrinkingRadius_zero 1 1 1 one_pos

/-- Witness for the finite-lifetime theorem: the same solution lives on `[0, 1/4]`, so
`1/4 < t_v`. -/
example : (1 / 4 : ℝ) < vanishingTime 1 1 1 1 :=
  lifetime_lt_vanishingTime one_pos one_pos one_pos (shrinkingRadius 1 1 1 1) (by norm_num)
    (fun _ ht => (shrinkingRadius_hasDerivAt one_pos one_pos one_pos (t_lt_circle ht.2))
      |>.continuousAt.continuousWithinAt)
    (fun _ ht => shrinkingRadius_pos one_pos one_pos one_pos (t_lt_circle ht.2))
    (fun _ ht => shrinkingRadius_hasDerivAt one_pos one_pos one_pos (t_lt_circle ht.2.le))
    (shrinkingRadius_zero 1 1 1 one_pos)

/-- Witness for the sphere law: the explicit solution with `k = 2`, `M = γ = R₀ = 1`
(vanishing time `1/4`) satisfies the hypotheses of `sphere_radius_sq` on `[0, 1/8]`. -/
example : ∀ t ∈ Icc (0 : ℝ) (1 / 8), shrinkingRadius 2 1 1 1 t ^ 2 = 1 ^ 2 - 4 * 1 * 1 * t := by
  have hlt : ∀ {t : ℝ}, t ≤ 1 / 8 → t < vanishingTime 2 1 1 1 := fun ht => by
    rw [sphere_vanishingTime]; norm_num; linarith
  refine sphere_radius_sq (shrinkingRadius 2 1 1 1) ?_ ?_ ?_ ?_
  · exact fun _ ht => (shrinkingRadius_hasDerivAt two_pos one_pos one_pos (hlt ht.2))
      |>.continuousAt.continuousWithinAt
  · exact fun _ ht => shrinkingRadius_pos two_pos one_pos one_pos (hlt ht.2.le)
  · intro t ht
    have h := shrinkingRadius_hasDerivAt two_pos one_pos one_pos (hlt ht.2.le)
    simpa [roundCurvature] using h
  · exact shrinkingRadius_zero 2 1 1 one_pos

/-- Known answer: circle with `M = 1`, `γ = 2`, `R₀ = 5` vanishes at `t_v = 25/4`. -/
example : vanishingTime 1 1 2 5 = 25 / 4 := by rw [circle_vanishingTime]; norm_num

/-- Known answer: the same circle has radius `3` at `t = 4`. -/
example : shrinkingRadius 1 1 2 5 4 = 3 := by
  rw [shrinkingRadius, show (5 : ℝ) ^ 2 - 2 * ((1 : ℕ) : ℝ) * 1 * 2 * 4 = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Known answer: a sphere with `M = γ = 1`, `R₀ = 2` vanishes at `t_v = 1`. -/
example : vanishingTime 2 1 1 2 = 1 := by rw [sphere_vanishingTime]; norm_num

/-- Known answer: a sphere of radius `4` with `M = 3`, `γ = 2` moves at speed `3`. -/
example : interfaceVelocity 3 2 (roundCurvature 2 4) = 3 := by
  simp [interfaceVelocity, roundCurvature]; norm_num

/-- Known answer: the explicit radius is `0` at the vanishing time. -/
example : shrinkingRadius 1 1 2 5 (25 / 4) = 0 := by
  have h := shrinkingRadius_vanishingTime (k := 1) (M := 1) (γ := 2) 5 one_pos one_pos two_pos
  rwa [show vanishingTime 1 1 2 5 = 25 / 4 by rw [circle_vanishingTime]; norm_num] at h

end Coelestis.Microstructure.Test.CDM
