import Coelestis.ContinuumMechanics.CompressibleBernoulliEnthalpy

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Non-vacuity witness: uniform density `ρ = 1`, pressure `p = c²`, speed `v(s) = s` and
potential `Φ(s) = −s²/2` satisfy every hypothesis of the isothermal theorem (the Euler
equation reads `s · 1 = −0/1 − (−s)`). -/
example (c a b : ℝ) :
    a ^ 2 / 2 + c ^ 2 * Real.log 1 + -(a * a / 2) =
      b ^ 2 / 2 + c ^ 2 * Real.log 1 + -(b * b / 2) :=
  isothermal_bernoulli_streamline c (fun s => s) (fun _ => c ^ 2 * 1) (fun _ => 1)
    (fun s => -(s * s / 2)) (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun s => -s)
    (fun _ => show (0 : ℝ) < 1 from one_pos)
    (fun s => hasDerivAt_id' s)
    (fun _ => hasDerivAt_const _ _)
    (fun _ => hasDerivAt_const _ _)
    (fun s => show HasDerivAt (fun x : ℝ => -(x * x / 2)) (-s) s from
      ((((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const 2).fun_neg).congr_deriv (by ring))
    (fun _ => rfl)
    (fun s => show s * 1 = -0 / 1 - -s by ring) a b

/-- Known answer: the isothermal enthalpy vanishes at unit density. -/
example (c : ℝ) : (fun y : ℝ => c ^ 2 * Real.log y) 1 = 0 := by simp

/-- Known answer: the polytropic enthalpy with `K = 1`, `γ = 2` equals `2` at unit density. -/
example : (1 : ℝ) * 2 / (2 - 1) * (1 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by
  rw [Real.one_rpow]
  norm_num

end Coelestis.ContinuumMechanics
