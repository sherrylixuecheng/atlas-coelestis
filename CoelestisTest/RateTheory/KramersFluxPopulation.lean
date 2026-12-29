import Coelestis.RateTheory.KramersFluxPopulation

/-! # Kramers flux over population: witnesses and known answers (RT-08.6–RT-08.9)

1. **Known answer (profile width)**: `κ = βλ/(2γ) = 1` for `γ = 1`, `β = 2`, `λ = 1`.
2. **Known answer (well density)**: `ρ_w(0, 0) = 1` (energy zero at the well bottom).
3. **Known answer (barrier density)**: on the barrier top at zero velocity with `ΔU = 0`, the Gibbs
   factor is `1`, so `ρ_b(0, 0) = ζ(0)`.
4. **Non-vacuity (stationarity)**: `γ = β = λ = 1`, `ω_b = √2` satisfy `λ(λ + γ) = ω_b²`, and
   the barrier density is stationary at every point.
5. **Known answer (flux over population)**: with `ω_w = 2π`, `ΔU = 0`, `γ = β = λ = 1`, `C = 3`,
   the thermal rate is `1` and `j/n = √(1/2)`.
6. **Non-vacuity (escape rate)**: `ω_w = 1`, `ω_b = √2`, `γ = β = λ = 1`, `C = 1`, `ΔU = 0` meet
   every hypothesis of `kramersFlux_div_population_eq_escapeRate`.
-/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory Coelestis.ClassicalDynamics

example : kramersProfileWidth 1 2 1 = 1 := by
  norm_num [kramersProfileWidth]

example : kramersWellDensity 1 1 0 0 = 1 := by
  simp [kramersWellDensity, langevinGibbs, langevinHamiltonian, kramersWellPotential]

example (γ β reactive : ℝ) (ωBarrier : ℝ) :
    kramersBarrierDensity ωBarrier γ β 0 reactive 0 0 = kramersBarrierProfile γ β reactive 0 := by
  simp [kramersBarrierDensity, langevinGibbs, langevinHamiltonian, kramersBarrierPotential]

private theorem sqrt_two_char : (1 : ℝ) * (1 + 1) = Real.sqrt 2 ^ 2 := by
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

example (q v : ℝ) :
    kramersOp 1 1 1 (kramersBarrierPotential (Real.sqrt 2) 0)
      (kramersBarrierDensity (Real.sqrt 2) 1 1 0 1) q v = 0 :=
  kramersBarrierDensity_stationary (Real.sqrt 2) 1 1 0 1 one_pos one_pos one_pos sqrt_two_char q v

example :
    kramersBarrierFlux (fun q v => 3 * kramersBarrierDensity 7 1 1 0 1 q v) /
        kramersPopulation (fun q v => 3 * kramersWellDensity (2 * Real.pi) 1 q v) =
      Real.sqrt (1 / 2) := by
  rw [kramersFlux_div_population (2 * Real.pi) 7 1 1 0 1 3 (by positivity) one_pos one_pos one_pos
    (by norm_num)]
  simp only [kramersThermalRate, mul_zero, neg_zero, Real.exp_zero, mul_one]
  rw [div_self (by positivity : (2 * Real.pi) ≠ 0)]
  norm_num

example :
    kramersBarrierFlux (fun q v => 1 * kramersBarrierDensity (Real.sqrt 2) 1 1 0 1 q v) /
        kramersPopulation (fun q v => 1 * kramersWellDensity 1 1 q v) =
      kramersEscapeRate 1 (Real.sqrt 2) 1 1 0 :=
  kramersFlux_div_population_eq_escapeRate 1 (Real.sqrt 2) 1 1 0 1 1 one_pos
    (Real.sqrt_pos.2 (by norm_num)) one_pos one_pos one_pos sqrt_two_char one_ne_zero

end CoelestisTest.RateTheory
