import Coelestis.Elasticity.KelvinOffPoleNavier

/-! EA-21 · Tests for the off-pole Navier balance of the Kelvin displacement.

Known answers: at `x = (1, 2, 2)` (so `|x| = 3`) with `μ = 1`, `ν = 1/4` and axial load
`F = e₀`, the inverse radius is `1/3` and the displacement component along the load is
`(2·(1/3) + 1/27)/(12π) = 19/(324π)`; at `x = e₀` with `ν = 0` and transverse load `e₁` the
transverse component is `3/(16π)`.
Witness: the Navier balance at the generic off-axis point `(1, 2, 2)` with `μ = 2`, `ν = 1/4`
and a transverse load `F = e₁`. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

private lemma invRadius_122 : kelvinInvRadius ![1, 2, 2] = 1 / 3 := by
  have h : (∑ i, (![1, 2, 2] : Fin 3 → ℝ) i ^ 2) = 3 ^ 2 := by
    norm_num [Fin.sum_univ_three]
  rw [kelvinInvRadius, h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Known answer: the axial component at the off-axis point `(1, 2, 2)`. -/
example : kelvinDisplacement 1 (1 / 4) ![1, 0, 0] ![1, 2, 2] 0 = 19 / (324 * Real.pi) := by
  rw [kelvinDisplacement, invRadius_122]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp [Fin.sum_univ_three]
  field_simp
  ring

/-- Known answer: the transverse component at `e₀` for a transverse load. -/
example : kelvinDisplacement 1 0 ![0, 1, 0] ![1, 0, 0] 1 = 3 / (16 * Real.pi) := by
  have h : kelvinInvRadius ![1, 0, 0] = 1 := by
    simp [kelvinInvRadius, Fin.sum_univ_three]
  rw [kelvinDisplacement, h]
  simp [Fin.sum_univ_three]

/-- Witness: the Navier balance at a generic off-axis point with nonzero Poisson ratio. -/
example :
    (1 - 2 * (1 / 4 : ℝ)) *
      (∑ j, kelvinPartial (kelvinPartial
        (fun y => kelvinDisplacement 2 (1 / 4) ![0, 1, 0] y 1) j) j ![1, 2, 2]) +
      (∑ j, kelvinPartial (kelvinPartial
        (fun y => kelvinDisplacement 2 (1 / 4) ![0, 1, 0] y j) j) 1 ![1, 2, 2]) = 0 :=
  kelvin_off_pole_navier 2 (1 / 4) ![0, 1, 0] ![1, 2, 2] (by norm_num [Fin.sum_univ_three]) 1

end Coelestis.Elasticity
