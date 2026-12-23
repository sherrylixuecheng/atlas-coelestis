import Coelestis.ContinuumMechanics.DynamicSimilarity

set_option autoImplicit false

/-!
# Tests for FL-11 · Reynolds dynamic similarity

Plane Couette flow `v = (U y/h, 0, 0)` (lean-mechanics `couetteVel`) between a plate at rest at
`y = 0` and a plate moving with speed `U` at `y = h`, with constant pressure and no body force.

1. **The hypotheses can hold together** (the statements are not vacuous): for any nonzero
   `ρ, U, h` Couette flow solves the dimensional Navier–Stokes equations, so FL-11.1 applies and gives
   a solution of the nondimensional equations; FL-11.3 produces a second solution at another scale
   with the same Reynolds number.
2. **Known answers**:
   * `Re = UL/ν`: water-like `U = 1`, `L = 2`, `ν = 1/2` gives `Re = 4`; with `ν = μ/ρ`,
     `ρ = 1000`, `μ = 1/1000`, `U = 1/10`, `L = 1/100` gives `Re = 1000`.
   * The inviscid case: `μ = 0` gives `Re⁻¹ = 0` (Lean's `x / 0 = 0`, `0⁻¹ = 0`).
   * With scales `U` and `L = h`, the nondimensional Couette velocity is the unit Couette flow
     `(ỹ, 0, 0)`, independent of `U` and `h`.
   * The nondimensional pressure of a constant pressure `p₀` is `p₀/(ρU²)`.
-/

namespace Coelestis.ContinuumMechanics.Test

open ContinuumMechanics.Fluids Coelestis.ContinuumMechanics

/-- Couette flow as a time-dependent field. -/
private noncomputable def couette (U h : ℝ) : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ := fun _ => couetteVel U h

private theorem couette_isNavierStokes (ρ μ U h p₀ : ℝ) :
    IsNavierStokes ρ μ (couette U h) (fun _ _ => p₀) 0 :=
  (couette_isSteadyNavierStokes (ρ := ρ) (μ := μ) (U := U) (h := h) (p₀ := p₀)).isNavierStokes

/-- Test 1a: all hypotheses of FL-11.1 hold for Couette flow, and its nondimensional fields solve
the nondimensional equations. -/
example (ρ μ U h p₀ : ℝ) (hρ : ρ ≠ 0) (hU : U ≠ 0) (hh : h ≠ 0) :
    IsNavierStokes 1 (reynoldsNumber U h (μ / ρ))⁻¹ (nondimVelocity U h (couette U h))
      (nondimPressure ρ U h (fun _ _ => p₀)) (nondimForce U h 0) :=
  (navierStokes_iff_nondimensional hρ hU hh _ _ _).1 (couette_isNavierStokes ρ μ U h p₀)

/-- Test 1b: FL-11.3 for Couette flow of water-like data (`ρ = 1000`, `μ = 1/1000`, `U = 1`,
`h = 1`, so `ν = 10⁻⁶`) scaled to a model with `ρ = 1`, `μ = 10⁻⁶`, `U = 10`, `h = 1/10`; both
have `Re = 10⁶`. -/
example (p₀ : ℝ) :
    IsNavierStokes (1 : ℝ) (1 / 1000000)
      (fun t x => ((10 : ℝ) / 1) • couette 1 1 ((1 / 1) / ((1 / 10) / 10) * t) (((1 : ℝ) / (1 / 10)) • x))
      (fun t x => (1 * (10 : ℝ) ^ 2) / (1000 * 1 ^ 2) *
        (fun _ _ => p₀) ((1 / 1) / ((1 / 10) / 10) * t) (((1 : ℝ) / (1 / 10)) • x))
      (fun t x => (((10 : ℝ) ^ 2 / (1 / 10)) / (1 ^ 2 / 1)) •
        (0 : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) ((1 / 1) / ((1 / 10) / 10) * t) (((1 : ℝ) / (1 / 10)) • x)) :=
  rescaled_isNavierStokes (ρ₁ := 1000) (μ₁ := 1 / 1000) (U₁ := 1) (L₁ := 1)
    (ρ₂ := 1) (μ₂ := 1 / 1000000) (U₂ := 10) (L₂ := 1 / 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _
    (by norm_num [reynoldsNumber]) (couette_isNavierStokes _ _ 1 1 p₀)

/-- Test 2a: `Re = UL/ν = 1 · 2 / (1/2) = 4`. -/
example : reynoldsNumber 1 2 (1 / 2) = 4 := by norm_num [reynoldsNumber]

/-- Test 2b: `Re = ρUL/μ = 1000 · (1/10) · (1/100) / (1/1000) = 1000`. -/
example : reynoldsNumber (1 / 10) (1 / 100) ((1 / 1000) / 1000) = 1000 := by
  norm_num [reynoldsNumber]

/-- Test 2c: the inviscid limit, `μ = 0` gives `Re⁻¹ = 0`. -/
example (ρ U L : ℝ) : (reynoldsNumber U L (0 / ρ))⁻¹ = 0 := by simp [reynoldsNumber]

/-- Test 2d: the nondimensional Couette velocity with scales `U` and `h` is the unit Couette flow. -/
example (U h : ℝ) (hU : U ≠ 0) (hh : h ≠ 0) :
    nondimVelocity U h (couette U h) = couette 1 1 := by
  funext t x i
  fin_cases i <;> simp [nondimVelocity, couette, couetteVel]
  field_simp

/-- Test 2e: the nondimensional pressure of a constant pressure `p₀` is `p₀/(ρU²)`. -/
example (ρ U L p₀ : ℝ) :
    nondimPressure ρ U L (fun (_ : ℝ) (_ : Fin 3 → ℝ) => p₀) = fun _ _ => p₀ / (ρ * U ^ 2) := by
  funext t x; simp [nondimPressure, div_eq_inv_mul]

end Coelestis.ContinuumMechanics.Test
