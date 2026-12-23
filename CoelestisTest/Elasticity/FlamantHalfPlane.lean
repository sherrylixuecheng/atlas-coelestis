import Coelestis.Elasticity.FlamantHalfPlane

/-!
# Flamant line load: tests

Non-vacuity: the point `(1, 1)` is away from the load (`r² = 2 ≠ 0`), the surface point `x = 1`
is away from the load, and the depth `h = 1` is positive, so every headline theorem applies.
Known answers: directly below the load at depth `1`, with `P = π`, the normal stress is
`σ_yy(0, 1) = −2` and `σ_xx(0, 1) = σ_xy(0, 1) = 0`; at `(1, 1)` the shear stress is `−1/2`.
-/

set_option autoImplicit false

namespace CoelestisTest.Elasticity

open Coelestis.Elasticity Real

/-- Non-vacuity: the hypotheses of the equilibrium, surface and load-balance results hold at
`(x, y) = (1, 1)`, `x = 1`, `h = 1`; the conclusions are then available. -/
example (P : ℝ) :
    deriv (fun s => flamantSigmaXX P s 1) 1 + deriv (fun s => flamantSigmaXY P 1 s) 1 = 0 ∧
      deriv (fun s => flamantSigmaXY P s 1) 1 + deriv (fun s => flamantSigmaYY P 1 s) 1 = 0 ∧
      ∫ x : ℝ, flamantSigmaYY P x 1 = -P := by
  have hr : (1 : ℝ) ^ 2 + 1 ^ 2 ≠ 0 := by norm_num
  exact ⟨flamant_equilibrium_x P 1 1 hr, flamant_equilibrium_y P 1 1 hr,
    flamant_normal_load_balance P 1 one_pos⟩

/-- Non-vacuity of the surface condition at `x = 1`. -/
example (P : ℝ) :
    Filter.Tendsto (fun y => flamantSigmaYY P 1 y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  flamant_traction_free_normal P 1 one_ne_zero

/-- Known answer: on the load axis at unit depth with `P = π`, `σ_yy = −2`. -/
example : flamantSigmaYY π 0 1 = -2 := by
  unfold flamantSigmaYY
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Known answer: on the load axis the horizontal and shear stresses vanish. -/
example (P : ℝ) : flamantSigmaXX P 0 1 = 0 ∧ flamantSigmaXY P 0 1 = 0 := by
  constructor <;> simp [flamantSigmaXX, flamantSigmaXY]

/-- Known answer: `σ_xy(1, 1) = −1/2` for `P = π`. -/
example : flamantSigmaXY π 1 1 = -1 / 2 := by
  unfold flamantSigmaXY
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

end CoelestisTest.Elasticity
