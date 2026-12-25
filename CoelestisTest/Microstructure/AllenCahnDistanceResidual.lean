import Coelestis.Microstructure.AllenCahnDistanceResidual

/-!
# Tests for MK-14 · Allen–Cahn residual in signed-distance coordinates

**Known answers.** The standing wave `tanh(x/(√2 ε))` vanishes at the interface, and at
`x = √2 · log 2` (with `ε = 1`) it equals `tanh(log 2) = 3/5`.

**Witnesses.** At thickness `ε = 1`, distance `s = 1` and eikonal gradient `|∇d|² = 1`:
equal time derivative and Laplacian (`d_t = Δd = 2`) give zero residual, and unequal ones
(`d_t = 3`, `Δd = 2`) give a nonzero residual. With `|∇d|² = 4` the exact residual identity
equals `φ'(s)(d_t − Δd) − 3 φ''(s)`.
-/
set_option autoImplicit false

namespace Coelestis.Microstructure.AllenCahnDistanceResidualTest

open Coelestis.Microstructure

/-- **Known answer.** The profile vanishes on the interface. -/
example : allenCahnWave 1 0 = 0 := by simp [allenCahnWave]

/-- **Known answer.** `tanh(log 2) = 3/5`. -/
example : allenCahnWave 1 (√2 * Real.log 2) = 3 / 5 := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [allenCahnWave, show √2 * Real.log 2 / (√2 * 1) = Real.log 2 by field_simp,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

/-- **Witness.** `d_t = Δd` with the eikonal constraint gives zero residual. -/
example : deriv (allenCahnWave 1) 1 * 2 -
      (deriv (deriv (allenCahnWave 1)) 1 * 1 + deriv (allenCahnWave 1) 1 * 2) +
      (allenCahnWave 1 1 ^ 3 - allenCahnWave 1 1) / 1 ^ 2 = 0 :=
  (allenCahn_distance_residual_eikonal_iff one_pos rfl).mpr rfl

/-- **Witness.** `d_t ≠ Δd` gives a nonzero residual. -/
example : deriv (allenCahnWave 1) 1 * 3 -
      (deriv (deriv (allenCahnWave 1)) 1 * 1 + deriv (allenCahnWave 1) 1 * 2) +
      (allenCahnWave 1 1 ^ 3 - allenCahnWave 1 1) / 1 ^ 2 ≠ 0 := by
  intro h
  have := (allenCahn_distance_zero_residual_iff one_pos).mp h
  norm_num at this

/-- **Witness.** Off the eikonal constraint (`|∇d|² = 4`) the identity keeps the curvature term
`φ''(s) (1 − 4)`. -/
example : deriv (allenCahnWave 1) 1 * 3 -
      (deriv (deriv (allenCahnWave 1)) 1 * 4 + deriv (allenCahnWave 1) 1 * 2) +
      (allenCahnWave 1 1 ^ 3 - allenCahnWave 1 1) / 1 ^ 2 =
    deriv (allenCahnWave 1) 1 - 3 * deriv (deriv (allenCahnWave 1)) 1 := by
  rw [allenCahn_distance_residual one_pos]; ring

/-- The profile slope is strictly positive away from the interface. -/
example : 0 < deriv (allenCahnWave 1) 5 := allenCahnWave_deriv_pos one_pos 5

end Coelestis.Microstructure.AllenCahnDistanceResidualTest
