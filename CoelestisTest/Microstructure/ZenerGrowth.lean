import Coelestis.Microstructure.ZenerGrowth

/-!
# Tests for MK-03 · Diffusion-controlled precipitate growth

1. **The hypotheses can hold together** (the statements are not vacuous): the explicit thickness
   `√(2 k D t)` with `k = 1/2`, `D = 1`, starting from zero thickness, is continuous on `[0, 1]`,
   positive on `(0, 1]` and solves Zener's law on `(0, 1)`, so the parabolic law and the
   growth-from-zero theorem apply to it. The same function with `ṙ = k D / r` satisfies the
   hypotheses of the spherical law. A composition triple `c_i = 0.1 < c_∞ = 0.2 < c_p = 1.1` gives a
   supersaturation strictly between 0 and 1.
2. **Known answers**: `c_i = 1`, `c_∞ = 2`, `c_p = 5` give `k = 1/4`; with `k = 1/4`, `D = 2`,
   `X₀ = 0` the thickness at `t = 9` is `√(2 · (1/4) · 2 · 9) = 3`; with `X₀ = 3`, `k = 2`,
   `D = 1` the thickness at `t = 4` is `√(9 + 16) = 5`; the rate at `X = 3` for `k = 1/4`, `D = 6`
   is `1/2`.
-/

namespace Coelestis.Microstructure.ZenerGrowthTest

open Real Set Coelestis.Microstructure

private lemma pos_of_mem {t : ℝ} (ht : 0 < t) : 0 < zenerThickness (1 / 2) 1 0 t :=
  zenerThickness_pos (by norm_num) one_pos ht.le (Or.inr ht)

private lemma deriv_of_mem {t : ℝ} (ht : 0 < t) :
    HasDerivAt (zenerThickness (1 / 2) 1 0)
      (zenerGrowthRate (1 / 2) 1 (zenerThickness (1 / 2) 1 0 t)) t :=
  zenerThickness_hasDerivAt (by norm_num) one_pos ht.le (Or.inr ht)

private lemma cont_Icc : ContinuousOn (zenerThickness (1 / 2) 1 0) (Icc 0 1) := by
  unfold zenerThickness; fun_prop

/-- Witness: the explicit thickness from zero (`k = 1/2`, `D = 1`) satisfies every hypothesis of
the parabolic law on `[0, 1]`, which returns `X(t)² = 0 + t`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    zenerThickness (1 / 2) 1 0 t ^ 2 = 0 ^ 2 + 2 * (1 / 2) * 1 * t :=
  zener_thickness_sq _ cont_Icc (fun _ ht => pos_of_mem ht.1) (fun _ ht => deriv_of_mem ht.1)
    (zenerThickness_zero _ _ le_rfl)

/-- Witness: the same function satisfies the hypotheses of the growth-from-zero theorem. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    zenerThickness (1 / 2) 1 0 t = Real.sqrt (2 * (1 / 2) * 1 * t) :=
  zener_growth_from_zero _ cont_Icc (fun _ ht => pos_of_mem ht.1) (fun _ ht => deriv_of_mem ht.1)
    (zenerThickness_zero _ _ le_rfl)

/-- Witness for the spherical law, with `ṙ = k D / r` so that `r ṙ = k D`. -/
example : ∀ t ∈ Icc (0 : ℝ) 1,
    zenerThickness (1 / 2) 1 0 t ^ 2 = 0 ^ 2 + 2 * (1 / 2) * 1 * t :=
  zener_sphere_radius_sq _ (fun t => zenerGrowthRate (1 / 2) 1 (zenerThickness (1 / 2) 1 0 t))
    cont_Icc (fun _ ht => pos_of_mem ht.1) (fun _ ht => deriv_of_mem ht.1)
    (fun _ ht => by
      have := (pos_of_mem ht.1).ne'
      simp only [zenerGrowthRate]; field_simp)
    (zenerThickness_zero _ _ le_rfl)

/-- Witness: admissible compositions give `0 < k < 1`. -/
example : 0 < supersaturation 0.2 0.1 1.1 ∧ supersaturation 0.2 0.1 1.1 < 1 :=
  supersaturation_pos_lt_one (by norm_num) (by norm_num)

/-- Known answer: `c_i = 1`, `c_∞ = 2`, `c_p = 5` give `k = 1/4`. -/
example : supersaturation 2 1 5 = 1 / 4 := by norm_num [supersaturation]

/-- Known answer: from zero thickness with `k = 1/4`, `D = 2`, the thickness at `t = 9` is `3`. -/
example : zenerThickness (1 / 4) 2 0 9 = 3 := by
  rw [zenerThickness, show (0 : ℝ) ^ 2 + 2 * (1 / 4) * 2 * 9 = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Known answer: `X₀ = 3`, `k = 2`, `D = 1`, `t = 4` give `X = 5`. -/
example : zenerThickness 2 1 3 4 = 5 := by
  rw [zenerThickness, show (3 : ℝ) ^ 2 + 2 * 2 * 1 * 4 = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Known answer: the rate at `X = 3` for `k = 1/4`, `D = 6` is `1/2`. -/
example : zenerGrowthRate (1 / 4) 6 3 = 1 / 2 := by norm_num [zenerGrowthRate]

end Coelestis.Microstructure.ZenerGrowthTest
