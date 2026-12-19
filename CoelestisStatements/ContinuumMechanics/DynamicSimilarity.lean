import ContinuumMechanics.Fluids.Viscous

set_option autoImplicit false

/-!
# FL-11 · Reynolds dynamic similarity for incompressible Navier–Stokes (statement)

**Theory.** An incompressible Newtonian fluid of constant density `ρ` and dynamic viscosity `μ`
(kinematic viscosity `ν = μ/ρ`) obeys the Navier–Stokes equations
`ρ(∂ₜu + (u·∇)u) = −∇p + μΔu + ρg`, `div u = 0`. Choose a velocity scale `U` and a length scale `L`
(time scale `L/U`, pressure scale `ρU²`) and write `x = L x̃`, `t = (L/U) t̃`, `u = U ũ`, `p = ρU² p̃`,
`g = (U²/L) g̃`. Reynolds' observation (1883) is that the equations then read
`∂ₜ̃ũ + (ũ·∇̃)ũ = −∇̃p̃ + Re⁻¹ Δ̃ũ + g̃`, `div ũ = 0`, with the single parameter
`Re = UL/ν = ρUL/μ`. Consequently two flows with the same Reynolds number whose nondimensional data
coincide are solutions together: a scale model at the same `Re` reproduces the full-size flow.

**Setting.** Fields on all of space–time `ℝ × ℝⁿ` (`Fin n → ℝ`), velocity
`v : ℝ → (Fin n → ℝ) → Fin n → ℝ`, pressure `p`, body force per unit mass `g`. The Navier–Stokes
system is the predicate `IsNavierStokes ρ μ v p g` of the vendored lean-mechanics library
(`ContinuumMechanics.Fluids.Viscous`): pointwise momentum balance `ρ • accel v = −grad p + μ • vecLap v + ρ • g`
and `divergence v = 0`, with all derivatives the Fréchet partial derivatives `pd`. The nondimensional
system is the same predicate with density `1` and viscosity `Re⁻¹`. Assumptions, all explicit
hypotheses: `ρ ≠ 0`, `U ≠ 0`, `L ≠ 0` (physically all three are positive). No smoothness hypothesis
is needed: `x ↦ L x` is a linear isomorphism, so the chain rule for the rescaled fields holds for
arbitrary functions (where a field is not differentiable both sides use Mathlib's junk value `0`).
`Re⁻¹` is written `(reynoldsNumber U L (μ / ρ))⁻¹ = μ/(ρUL)`; for `μ = 0` Lean's `0⁻¹ = 0` gives the
inviscid limit `Re = ∞`, consistent with the dimensional equations (the Euler equations).

Three propositions:
* FL-11.1 `navierStokes_iff_nondimensional`: `(v, p, g)` solves Navier–Stokes with `(ρ, μ)` iff its
  nondimensional fields `(ṽ, p̃, g̃)` solve it with density `1` and viscosity `Re⁻¹`.
* FL-11.2 `dynamic_similarity`: if two flows (each with its own `ρ, μ, U, L`) have equal Reynolds
  numbers and equal nondimensional velocity, pressure and force fields, then one solves its
  Navier–Stokes system iff the other does.
* FL-11.3 `rescaled_isNavierStokes`: if `(v, p, g)` solves Navier–Stokes with `(ρ₁, μ₁)`, then for
  any `(ρ₂, μ₂, U₂, L₂)` with the same Reynolds number the flow rescaled by the velocity ratio
  `U₂/U₁`, length ratio `L₂/L₁`, time ratio `(L₂/U₂)/(L₁/U₁)` and pressure ratio
  `ρ₂U₂²/(ρ₁U₁²)` (force ratio `(U₂²/L₂)/(U₁²/L₁)`) solves Navier–Stokes with `(ρ₂, μ₂)`.

**Not covered here.** Flows in a bounded or exterior domain with boundary and initial conditions:
"similar boundary data" is represented only by equality of the nondimensional fields on all of
space–time (a no-slip or inflow condition on a scaled boundary transfers in the same way but is not
stated). Uniqueness of Navier–Stokes solutions, which would be needed to conclude that equal `Re`
and equal nondimensional boundary/initial data force similar flows, is not claimed. Compressible
flow (Mach number), free surfaces (Froude, Weber numbers), heat transfer (Prandtl, Péclet), variable
viscosity, and the Buckingham π theorem (FD-05) itself are not used or stated; turbulence and the
laminar–turbulent transition studied by Reynolds are not addressed.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/ContinuumMechanics/DynamicSimilarity.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id FL-11 (propositions
FL-11.1, FL-11.2, FL-11.3).
-/

open ContinuumMechanics.Fluids ContinuumMechanics.Korn

namespace Coelestis.ContinuumMechanics

variable {n : ℕ}

/-- The **Reynolds number** `Re = U L / ν` of a flow with velocity scale `U`, length scale `L` and
kinematic viscosity `ν = μ / ρ`. -/
noncomputable def reynoldsNumber (U L ν : ℝ) : ℝ := U * L / ν

/-- The **nondimensional velocity** `ũ(t̃, x̃) = u((L/U) t̃, L x̃) / U` of a velocity field `u` with
velocity scale `U` and length scale `L` (time scale `L/U`). -/
noncomputable def nondimVelocity (U L : ℝ) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) :
    ℝ → (Fin n → ℝ) → Fin n → ℝ :=
  fun t x => U⁻¹ • v (L / U * t) (L • x)

/-- The **nondimensional pressure** `p̃(t̃, x̃) = p((L/U) t̃, L x̃) / (ρ U²)`. -/
noncomputable def nondimPressure (ρ U L : ℝ) (p : ℝ → (Fin n → ℝ) → ℝ) :
    ℝ → (Fin n → ℝ) → ℝ :=
  fun t x => (ρ * U ^ 2)⁻¹ * p (L / U * t) (L • x)

/-- The **nondimensional body force** (per unit mass) `g̃(t̃, x̃) = (L/U²) g((L/U) t̃, L x̃)`. -/
noncomputable def nondimForce (U L : ℝ) (g : ℝ → (Fin n → ℝ) → Fin n → ℝ) :
    ℝ → (Fin n → ℝ) → Fin n → ℝ :=
  fun t x => (L / U ^ 2) • g (L / U * t) (L • x)

/-- **Nondimensional Navier–Stokes equations** (FL-11.1). With velocity scale `U ≠ 0`, length scale
`L ≠ 0` and density `ρ ≠ 0`, `(v, p, g)` solves the incompressible Navier–Stokes equations with
density `ρ` and viscosity `μ` iff the nondimensional fields solve them with density `1` and viscosity
`Re⁻¹`, `Re = UL/(μ/ρ)`: the nondimensional equations contain no parameter other than `Re`. -/
theorem navierStokes_iff_nondimensional {ρ μ U L : ℝ} (hρ : ρ ≠ 0) (hU : U ≠ 0) (hL : L ≠ 0)
    (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (p : ℝ → (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → Fin n → ℝ) :
    IsNavierStokes ρ μ v p g ↔
      IsNavierStokes 1 (reynoldsNumber U L (μ / ρ))⁻¹ (nondimVelocity U L v)
        (nondimPressure ρ U L p) (nondimForce U L g) := by
  sorry

/-- **Reynolds dynamic similarity** (FL-11.2). Two flows, each with its own density, viscosity,
velocity scale and length scale, that have the same Reynolds number and the same nondimensional
velocity, pressure and body-force fields are Navier–Stokes solutions together. -/
theorem dynamic_similarity {ρ₁ μ₁ U₁ L₁ ρ₂ μ₂ U₂ L₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hU₁ : U₁ ≠ 0)
    (hL₁ : L₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hU₂ : U₂ ≠ 0) (hL₂ : L₂ ≠ 0)
    (v₁ v₂ : ℝ → (Fin n → ℝ) → Fin n → ℝ) (p₁ p₂ : ℝ → (Fin n → ℝ) → ℝ)
    (g₁ g₂ : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (hRe : reynoldsNumber U₁ L₁ (μ₁ / ρ₁) = reynoldsNumber U₂ L₂ (μ₂ / ρ₂))
    (hv : nondimVelocity U₁ L₁ v₁ = nondimVelocity U₂ L₂ v₂)
    (hp : nondimPressure ρ₁ U₁ L₁ p₁ = nondimPressure ρ₂ U₂ L₂ p₂)
    (hg : nondimForce U₁ L₁ g₁ = nondimForce U₂ L₂ g₂) :
    IsNavierStokes ρ₁ μ₁ v₁ p₁ g₁ ↔ IsNavierStokes ρ₂ μ₂ v₂ p₂ g₂ := by
  sorry

/-- **A scale model of a Navier–Stokes flow** (FL-11.3). If `(v, p, g)` solves Navier–Stokes with
`(ρ₁, μ₁)`, and `(ρ₂, μ₂, U₂, L₂)` has the same Reynolds number as `(ρ₁, μ₁, U₁, L₁)`, then the
flow rescaled to the new velocity, length, time and pressure scales solves Navier–Stokes with
`(ρ₂, μ₂)`. -/
theorem rescaled_isNavierStokes {ρ₁ μ₁ U₁ L₁ ρ₂ μ₂ U₂ L₂ : ℝ} (hρ₁ : ρ₁ ≠ 0) (hU₁ : U₁ ≠ 0)
    (hL₁ : L₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hU₂ : U₂ ≠ 0) (hL₂ : L₂ ≠ 0)
    (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (p : ℝ → (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (hRe : reynoldsNumber U₁ L₁ (μ₁ / ρ₁) = reynoldsNumber U₂ L₂ (μ₂ / ρ₂))
    (h : IsNavierStokes ρ₁ μ₁ v p g) :
    IsNavierStokes ρ₂ μ₂
      (fun t x => (U₂ / U₁) • v ((L₁ / U₁) / (L₂ / U₂) * t) ((L₁ / L₂) • x))
      (fun t x => (ρ₂ * U₂ ^ 2) / (ρ₁ * U₁ ^ 2) * p ((L₁ / U₁) / (L₂ / U₂) * t) ((L₁ / L₂) • x))
      (fun t x => ((U₂ ^ 2 / L₂) / (U₁ ^ 2 / L₁)) •
        g ((L₁ / U₁) / (L₂ / U₂) * t) ((L₁ / L₂) • x)) := by
  sorry

/-- Formalization result · Coordinate derivative under spatial dilation and amplitude scaling. -/
theorem pd_const_mul_comp_smul {L : ℝ} (hL : L ≠ 0) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (x : Fin n → ℝ) :
    pd (fun y => c * f (L • y)) j x = c * (L * pd f j (L • x)) := by
  sorry

/-- Proof auxiliary · Function form of the coordinate derivative scaling law. -/
theorem pd_const_mul_comp_smul_fun {L : ℝ} (hL : L ≠ 0) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (j : Fin n) :
    pd (fun y => c * f (L • y)) j = fun x => (c * L) * pd f j (L • x) := by
  sorry

/-- Formalization result · Ordinary derivative under argument and amplitude scaling. -/
theorem deriv_const_mul_comp_mul (c a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => c * f (a * s)) t = c * (a * deriv f (a * t)) := by
  sorry

section Scaled

variable {ρ U L : ℝ} (hL : L ≠ 0)
include hL

/-- Proof auxiliary · Scale transformation of nondimensional velocity derivatives. -/
theorem pd_nondimVelocity (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (i j : Fin n)
    (x : Fin n → ℝ) :
    pd (fun y => nondimVelocity U L v t y i) j x =
      U⁻¹ * (L * pd (fun y => v (L / U * t) y i) j (L • x)) := by
  sorry

/-- Scale transformation of velocity divergence. -/
theorem divergence_nondimVelocity (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    divergence (nondimVelocity U L v t) x =
      U⁻¹ * L * divergence (v (L / U * t)) (L • x) := by
  sorry

/-- Scale transformation of fluid acceleration. -/
theorem accel_nondimVelocity (hU : U ≠ 0) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    accel (nondimVelocity U L v) t x = (L / U ^ 2) • accel v (L / U * t) (L • x) := by
  sorry

/-- Scale transformation of the pressure gradient. -/
theorem grad_nondimPressure (p : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    grad (nondimPressure ρ U L p t) x = (L / (ρ * U ^ 2)) • grad (p (L / U * t)) (L • x) := by
  sorry

/-- Scale transformation of the velocity Laplacian. -/
theorem vecLap_nondimVelocity (hU : U ≠ 0) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    vecLap (nondimVelocity U L v t) x = (L ^ 2 / U) • vecLap (v (L / U * t)) (L • x) := by
  sorry

end Scaled

/-- Dimensional and nondimensional Navier–Stokes residuals are proportional. -/
theorem nondim_residual {ρ μ U L : ℝ} (hρ : ρ ≠ 0) (hU : U ≠ 0) (hL : L ≠ 0)
    (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (p : ℝ → (Fin n → ℝ) → ℝ)
    (g : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    (1 : ℝ) • accel (nondimVelocity U L v) t x -
        (-grad (nondimPressure ρ U L p t) x +
          (reynoldsNumber U L (μ / ρ))⁻¹ • vecLap (nondimVelocity U L v t) x +
          (1 : ℝ) • nondimForce U L g t x) =
      (L / (ρ * U ^ 2)) • (ρ • accel v (L / U * t) (L • x) -
        (-grad (p (L / U * t)) (L • x) + μ • vecLap (v (L / U * t)) (L • x) +
          ρ • g (L / U * t) (L • x))) := by
  sorry

end Coelestis.ContinuumMechanics
