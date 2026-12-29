import Coelestis.Elasticity.EllipticTorsionTraction

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion

example : ellipPhi 1 1 2 1 (![2, 0, 0] : Fin 3 → ℝ) = 0 := by
  norm_num [ellipPhi]

example :
    (((![2, 0, 0] : Fin 3 → ℝ) 0 / 2 ^ 2) * pd (ellipPhi 1 1 2 1) 1 ![2, 0, 0] -
     ((![2, 0, 0] : Fin 3 → ℝ) 1 / 1 ^ 2) * pd (ellipPhi 1 1 2 1) 0 ![2, 0, 0]) = 0 :=
  elliptic_torsion_lateral_traction_zero 1 1 2 1 ![2, 0, 0] (by norm_num) one_pos

-- ===== Appended 2026-12-25 by Claude Opus 5.5 medium (EA-31.2, EA-31.3) =====

/-- Known answer: for `μ = α = R = 1` the circular torque is `π/2`, so `∫Φ = π/4`. -/
example : (∫ p in disk 1, circPhi 1 1 1 (pt p)) = Real.pi / 4 := by
  have h := circ_torque_eq_two_integral_prandtl 1 1 1 zero_le_one
  rw [torque_circ zero_le_one] at h
  linarith

/-- Known answer: for `μ = α = a = b = 1` the elliptic torque is `π/2`, so `∫Φ = π/4`. -/
example : (∫ p in ellipse 1 1, ellipPhi 1 1 1 1 (pt p)) = Real.pi / 4 := by
  have h := ellip_torque_eq_two_integral_prandtl 1 1 1 1 one_pos one_pos
  rw [torque_ellip one_pos one_pos] at h
  norm_num at h
  linarith

-- ==== appended: R-POOL-3 (Claude Opus 5.5 medium, 2026-12-25) ====

/-- Known answer: the unit circular shaft (μ = α = R = 1) has 2∫∫Φ = T = π/2. -/
example : 2 * ∫ p in disk 1, circPhi 1 1 1 (pt p) = Real.pi / 2 := by
  rw [← circ_torque_eq_two_integral_prandtl 1 1 1 zero_le_one, torque_circ zero_le_one]
  ring

/-- Known answer: the 2-by-1 elliptic bar (μ = α = 1) has 2∫∫Φ = T = 8π/5. -/
example : 2 * ∫ p in ellipse 2 1, ellipPhi 1 1 2 1 (pt p) = 8 * Real.pi / 5 := by
  rw [← ellip_torque_eq_two_integral_prandtl 1 1 2 1 two_pos one_pos,
    torque_ellip two_pos one_pos]
  ring

end Coelestis.Elasticity
