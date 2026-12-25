import Coelestis.ContinuumMechanics.KolmogorovInertialLimit

/-! Tests for the Kolmogorov inertial limit at a moving separation (FL-15). -/

set_option autoImplicit false
namespace Coelestis.ContinuumMechanics

open Filter
open scoped Topology

/-- Witness with nonzero dissipation `ε = 1`, viscosity `ν n = 1/(n+1)`,
separation `r n = 1` inside `(0, 2)`, structure function `S₂ = t²/2` with
`D₂ = t`, and `S₃ = -4/5 t + 6 ν t`, so the viscous balance holds exactly and the
envelope `G = 1` controls `D₂`. The normalized third-order function
`-4/5 + 6/(n+1)` tends to the four-fifths value `-4/5`; this limit is also the
known answer, since the statement defines nothing. -/
example : Tendsto (fun n : ℕ => (-(4 / 5 : ℝ) * 1 * 1 + 6 * (1 / ((n : ℝ) + 1)) * 1) / 1)
    atTop (𝓝 (-(4 / 5 : ℝ) * 1)) := by
  refine kolmogorov_moving_separation (fun _ t => t ^ 2 / 2)
    (fun n t => -(4 / 5 : ℝ) * 1 * t + 6 * (1 / ((n : ℝ) + 1)) * t) (fun _ t => t)
    (fun n => 1 / ((n : ℝ) + 1)) (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 1) 1
    (fun n => by positivity) (fun n => by constructor <;> norm_num) ?_ ?_ ?_
    (fun n => by norm_num) ?_ tendsto_const_nhds
  · intro n s _
    convert (hasDerivAt_pow 2 s).div_const 2 using 1
    ring
  · intro n
    fun_prop
  · intro n s _
    convert (hasDerivAt_pow 5 s).const_mul (-(4 / 5 : ℝ)) using 1
    · funext t
      ring
    · ring
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

end Coelestis.ContinuumMechanics
