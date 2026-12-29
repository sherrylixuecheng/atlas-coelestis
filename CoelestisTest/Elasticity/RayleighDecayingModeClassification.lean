import Coelestis.Elasticity.RayleighDecayingModeClassification

/-!
# EA-63 · Known-speed checks for decaying Navier quadratures

For `λ = 0`, `μ = ρ = k = 1`, the exact squared Rayleigh speed is `3 - √5`.
The witness is a nonzero decaying solution of the actual half-space equations with
free traction. For a Poisson solid at half the shear speed, the same mode class is empty.
-/

namespace Coelestis.Elasticity.RayleighDecayingModeClassificationTest

/-- The zero-Poisson-ratio exact speed carries a physical traveling quadrature. -/
example : ∃ U W, IsDecayingRayleighQuadrature 0 1 1 1 (Real.sqrt (3 - Real.sqrt 5)) U W := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hx0 : 0 < 3 - Real.sqrt 5 := by nlinarith [hs, hs0]
  have hx1 : 3 - Real.sqrt 5 < 1 := by nlinarith [hs, hs0]
  have hc : 0 < Real.sqrt (3 - Real.sqrt 5) := Real.sqrt_pos.mpr hx0
  have hcT : Real.sqrt (3 - Real.sqrt 5) < Real.sqrt (1 / 1) := by
    rw [div_one]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  apply (rayleigh_decaying_quadrature_iff 0 1 1 1 _ one_pos one_pos (by norm_num)
    one_pos hc hcT).mpr
  have hCoef : (1 : ℝ) / (0 + 2 * 1) = 1 / 2 := by norm_num
  rw [hCoef, Real.sq_sqrt hx0.le, one_mul, div_one]
  unfold rayleighCubic
  linear_combination (1 - Real.sqrt 5) * hs

/-- At half of the shear speed, a unit Poisson solid has no nonzero free-surface mode
in this decaying quadrature. -/
example : ¬ ∃ U W, IsDecayingRayleighQuadrature 1 1 1 1 (1 / 2) U W := by
  have hcT : (1 / 2 : ℝ) < Real.sqrt (1 / 1) := by norm_num
  rw [rayleigh_decaying_quadrature_iff 1 1 1 1 _ one_pos one_pos (by norm_num)
    one_pos (by norm_num) hcT]
  unfold rayleighCubic
  norm_num

end Coelestis.Elasticity.RayleighDecayingModeClassificationTest
