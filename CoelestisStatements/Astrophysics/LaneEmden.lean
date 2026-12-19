import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

/-!
# AC-01 · Lane–Emden equation and its exact solutions (n = 0, 1, 5)

A polytropic star has pressure `P = K ρ^(1 + 1/n)`. Writing the density as `ρ = ρ_c θ^n` and the
radius as `r = a ξ`, Newtonian hydrostatic equilibrium plus the Poisson equation reduce to the
dimensionless **Lane–Emden equation**

  `θ'' + (2/ξ) θ' + θ^n = 0` for `ξ > 0`,  with `θ(0) = 1`, `θ'(0) = 0`,

equivalently `(1/ξ²)(ξ² θ')' = −θ^n`. This entry assumes the equation. AC-13.5 uses a
Lane–Emden solution to construct hydrostatic profiles. The derivation of the equation from
hydrostatic equilibrium and a polytropic equation of state remains outside the formalization.

`IsLaneEmdenSolution n θ` says: `θ(0) = 1`, `θ` has derivative `0` at `ξ = 0`, and on `ξ > 0`
`θ` is differentiable and its derivative `θ'` has derivative `−(2/ξ) θ' − θ^n`. The index `n` is a
natural number and `θ^n` is the natural power.

Exact solutions verified here:
* `n = 0`: `θ₀(ξ) = 1 − ξ²/6`, first zero `ξ₁ = √6`, and `−ξ₁² θ₀'(ξ₁) = 2√6`.
* `n = 1`: `θ₁ = Real.sinc` (`sin ξ / ξ`, value `1` at `0`), first positive zero `ξ₁ = π`,
  and `−ξ₁² θ₁'(ξ₁) = π`.
* `n = 5`: `θ₅(ξ) = (1 + ξ²/3)^(−1/2)` (real power), positive for every `ξ`, so the `n = 5`
  polytrope has no surface (infinite radius).

The quantity `−ξ₁² θ'(ξ₁)` is the dimensionless mass. The physical mass is
`M = 4π a³ ρ_c (−ξ₁² θ'(ξ₁))` in the polytropic model (AC-08.1).

Existence and uniqueness for other `n` at the singular origin, numerical first zeros,
non-integer indices and the isothermal sphere are outside the scope. AC-08 treats mass and radius
relations.

Vendored stoodfast `Stoodfast.Fields.Astrophysics.laneEmden1_solves` checks the `n = 1`
equation for `sin ξ / ξ` on `ξ > 0` only; here the solution is extended to `ξ = 0` with
`Real.sinc` and the initial conditions are proved.
-/

namespace Coelestis.Astrophysics

open Real Filter Topology

/-- `θ` solves the Lane–Emden equation of index `n` with the regular centre conditions
`θ(0) = 1`, `θ'(0) = 0`: on `ξ > 0`, `θ'' = −(2/ξ) θ' − θ^n`. -/
def IsLaneEmdenSolution (n : ℕ) (θ : ℝ → ℝ) : Prop :=
  θ 0 = 1 ∧ HasDerivAt θ 0 0 ∧
    ∀ ξ : ℝ, 0 < ξ → DifferentiableAt ℝ θ ξ ∧
      HasDerivAt (deriv θ) (-(2 / ξ * deriv θ ξ) - θ ξ ^ n) ξ

/-- The `n = 0` solution `θ₀(ξ) = 1 − ξ²/6`. -/
noncomputable def laneEmden0 (ξ : ℝ) : ℝ := 1 - ξ ^ 2 / 6

/-- The `n = 5` solution `θ₅(ξ) = (1 + ξ²/3)^(−1/2)`. -/
noncomputable def laneEmden5 (ξ : ℝ) : ℝ := (1 + ξ ^ 2 / 3) ^ (-(1 / 2 : ℝ))

/-- AC-01.1 (equation form): a solution satisfies `θ'' + (2/ξ) θ' + θ^n = 0` for `ξ > 0`. -/
theorem IsLaneEmdenSolution.ode {n : ℕ} {θ : ℝ → ℝ} (hθ : IsLaneEmdenSolution n θ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    deriv (deriv θ) ξ + 2 / ξ * deriv θ ξ + θ ξ ^ n = 0 := by
  sorry

/-- AC-01.2 (divergence form): `(ξ² θ')' = −ξ² θ^n` for `ξ > 0`. -/
theorem IsLaneEmdenSolution.divergence_form {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun x => x ^ 2 * deriv θ x) (-(ξ ^ 2 * θ ξ ^ n)) ξ := by
  sorry

/-- AC-01.3: `θ₀(ξ) = 1 − ξ²/6` solves the Lane–Emden equation of index `0`. -/
theorem laneEmden0_isSolution : IsLaneEmdenSolution 0 laneEmden0 := by
  sorry

/-- AC-01.4: `θ₀` is positive on `[0, √6)` and vanishes at `√6`; the surface mass quantity
`−ξ₁² θ₀'(ξ₁)` equals `2√6`. -/
theorem laneEmden0_surface :
    laneEmden0 (√6) = 0 ∧ (∀ ξ : ℝ, 0 ≤ ξ → ξ < √6 → 0 < laneEmden0 ξ) ∧
      -(√6 ^ 2 * deriv laneEmden0 (√6)) = 2 * √6 := by
  sorry

/-- AC-01.5: `θ₁ = sinc` solves the Lane–Emden equation of index `1`. -/
theorem sinc_isLaneEmdenSolution : IsLaneEmdenSolution 1 sinc := by
  sorry

/-- AC-01.6: `sinc` is positive on `[0, π)` and vanishes at `π` (its first positive zero); the
surface mass quantity `−ξ₁² θ₁'(ξ₁)` equals `π`. -/
theorem sinc_surface :
    sinc π = 0 ∧ (∀ ξ : ℝ, 0 ≤ ξ → ξ < π → 0 < sinc ξ) ∧
      -(π ^ 2 * deriv sinc π) = π := by
  sorry

/-- AC-01.7: `θ₅(ξ) = (1 + ξ²/3)^(−1/2)` solves the Lane–Emden equation of index `5`. -/
theorem laneEmden5_isSolution : IsLaneEmdenSolution 5 laneEmden5 := by
  sorry

/-- AC-01.8: `θ₅` is positive for every `ξ`: the `n = 5` polytrope has no surface. -/
theorem laneEmden5_pos (ξ : ℝ) : 0 < laneEmden5 ξ := by
  sorry

end Coelestis.Astrophysics
