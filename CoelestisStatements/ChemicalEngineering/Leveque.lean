import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# CE-14 · Lévêque similarity solution for the thermal entrance layer

In the constant-property model with linear near-wall velocity, keep only wall-normal
diffusion. Scale the coordinates so the dimensionless equation is
`3 y ∂ₓ T = ∂ᵧ² T`, with downstream distance `x > 0` and wall distance `y ≥ 0`.
The normalized temperature equals zero at the wall and tends to one away from it.

The variable `η = y x^(-1/3)` reduces the equation to `F'' + η² F' = 0`.
Integrating `exp(-η³/3)` and dividing by its integral over the positive half-line
gives the normalized profile. Its wall slope is proportional to `x^(-1/3)`.
The reduced equation is taken as the model; the error of the near-wall
approximation and the spectral solution of the full circular tube remain open here.
See the [similarity derivation of Belhocine and Wan Omar](https://doi.org/10.14483/23448350.12506).
-/

set_option autoImplicit false

namespace Coelestis.ChemicalEngineering

open Filter MeasureTheory Set
open scoped Topology

/-- The integrating factor for the derivative of the similarity profile. -/
noncomputable def levequeWeight (η : ℝ) : ℝ := Real.exp (-(1 / 3 : ℝ) * η ^ 3)

/-- The normalization of the similarity profile. -/
noncomputable def levequeNorm : ℝ := ∫ η in Ioi (0 : ℝ), levequeWeight η

/-- Dimensionless temperature, zero at the wall and one in the incoming fluid. -/
noncomputable def levequeTemperature (x y : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..(y * x ^ (-(1 / 3) : ℝ)), levequeWeight η) / levequeNorm

/-- The normalized profile satisfies both boundary values and the reduced PDE.
Its positive wall slope gives the inverse cubic-root transfer scaling. -/
theorem leveque_solution {x : ℝ} (hx : 0 < x) :
    levequeTemperature x 0 = 0 ∧
    Tendsto (levequeTemperature x) atTop (𝓝 1) ∧
    (∀ y : ℝ, 3 * y * deriv (fun z => levequeTemperature z y) x =
      deriv (deriv (levequeTemperature x)) y) ∧
    deriv (levequeTemperature x) 0 = x ^ (-(1 / 3) : ℝ) / levequeNorm ∧
    0 < levequeNorm := by
  sorry

/-- Away from the wall, the profile approaches the incoming temperature
as the downstream distance goes to zero from the right. -/
theorem leveque_inlet {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x => levequeTemperature x y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  sorry

end Coelestis.ChemicalEngineering
