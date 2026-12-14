import ContinuumMechanics.Fluids.Viscous

set_option autoImplicit false

/-!
# FL-11 · Reynolds dynamic similarity for incompressible Navier–Stokes (proof)

Proof of the statements in `CoelestisStatements/ContinuumMechanics/DynamicSimilarity.lean`, under the
same names. The Navier–Stokes predicate `IsNavierStokes` and the operators `pd`, `grad`,
`divergence`, `convect`, `accel`, `vecLap` are those of the vendored lean-mechanics library
(`ContinuumMechanics.Fluids.Viscous`).

Proof sketch:
1. Chain rule for the scalings. Because `x ↦ L x` (`L ≠ 0`) is a continuous linear equivalence,
   `∂ⱼ[f(L ·)](x) = L ∂ⱼf(L x)` holds with no differentiability assumption on `f`
   (`ContinuousLinearEquiv.comp_right_fderiv`); likewise `d/dt f(T t) = T f'(T t)`
   (`deriv_comp_mul_left`) and constant factors pass through derivatives over a field
   (`fderiv_const_smul_field`, `deriv_const_mul_field'`).
2. Hence, at the point `(t̃, x̃)` with `t = (L/U) t̃`, `x = L x̃`: `Dũ/Dt̃ = (L/U²) Du/Dt`,
   `∇p̃ = (L/(ρU²)) ∇p`, `Δũ = (L²/U) Δu`, `div ũ = (L/U) div u`, `g̃ = (L/U²) g`.
3. So the nondimensional momentum residual `Dũ/Dt̃ + ∇p̃ − Re⁻¹ Δũ − g̃` is `L/(ρU²)` times the
   dimensional residual `ρ Du/Dt + ∇p − μΔu − ρg`, with `Re⁻¹ = μ/(ρUL)`. Since `L/(ρU²) ≠ 0` and
   `(t̃, x̃) ↦ (t, x)` is a bijection, the two systems are equivalent (FL-11.1).
4. FL-11.2 applies FL-11.1 to both flows; FL-11.3 checks that the explicitly rescaled flow has the
   same nondimensional fields as the original and applies FL-11.2.

Catalogue id FL-11 (propositions FL-11.1, FL-11.2, FL-11.3).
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

/-! ### Chain rule for the scalings -/

/-- `∂ⱼ[c f(L ·)](x) = c L ∂ⱼf(L x)` for `L ≠ 0`, with no differentiability assumption. -/
theorem pd_const_mul_comp_smul {L : ℝ} (hL : L ≠ 0) (c : ℝ) (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (x : Fin n → ℝ) :
    pd (fun y => c * f (L • y)) j x = c * (L * pd f j (L • x)) := by
  set e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 L hL)
  have he : ∀ y, e y = L • y := fun y => rfl
  have hcomp : (fun y => c * f (L • y)) = c • (f ∘ e) := by
    funext y; simp [he]
  unfold pd
  rw [hcomp, fderiv_const_smul_field, Pi.smul_apply, ContinuousLinearEquiv.comp_right_fderiv]
  simp [he, map_smul]

/-- The pointwise-in-space version as a function equality. -/
theorem pd_const_mul_comp_smul_fun {L : ℝ} (hL : L ≠ 0) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (j : Fin n) :
    pd (fun y => c * f (L • y)) j = fun x => (c * L) * pd f j (L • x) := by
  funext x; rw [pd_const_mul_comp_smul hL]; ring

/-- `d/dt [c f(a t)] = c a f'(a t)`, with no differentiability assumption. -/
theorem deriv_const_mul_comp_mul (c a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    deriv (fun s => c * f (a * s)) t = c * (a * deriv f (a * t)) := by
  rw [deriv_const_mul_field']
  have := deriv_comp_mul_left (𝕜 := ℝ) a f t
  simp only [smul_eq_mul] at this
  rw [← this]

/-! ### The scaled operators -/

section Scaled

variable {ρ U L : ℝ} (hL : L ≠ 0)
include hL

theorem pd_nondimVelocity (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) (i j : Fin n)
    (x : Fin n → ℝ) :
    pd (fun y => nondimVelocity U L v t y i) j x =
      U⁻¹ * (L * pd (fun y => v (L / U * t) y i) j (L • x)) := by
  have : (fun y => nondimVelocity U L v t y i) =
      fun y => U⁻¹ * (fun z => v (L / U * t) z i) (L • y) := by
    funext y; simp [nondimVelocity]
  rw [this]
  exact pd_const_mul_comp_smul hL _ (fun z => v (L / U * t) z i) j x

theorem divergence_nondimVelocity (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    divergence (nondimVelocity U L v t) x =
      U⁻¹ * L * divergence (v (L / U * t)) (L • x) := by
  simp only [divergence, pd_nondimVelocity hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem accel_nondimVelocity (hU : U ≠ 0) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    accel (nondimVelocity U L v) t x = (L / U ^ 2) • accel v (L / U * t) (L • x) := by
  ext i
  simp only [accel_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, convect,
    pd_nondimVelocity hL]
  have hdt : dt (fun s y => nondimVelocity U L v s y i) t x =
      U⁻¹ * (L / U * dt (fun s y => v s y i) (L / U * t) (L • x)) := by
    unfold dt
    have : (fun s => nondimVelocity U L v s x i) =
        fun s => U⁻¹ * (fun r => v r (L • x) i) (L / U * s) := by
      funext s; simp [nondimVelocity]
    rw [this]
    exact deriv_const_mul_comp_mul _ _ (fun r => v r (L • x) i) t
  rw [hdt, mul_add, Finset.mul_sum]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [nondimVelocity, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem grad_nondimPressure (p : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) :
    grad (nondimPressure ρ U L p t) x = (L / (ρ * U ^ 2)) • grad (p (L / U * t)) (L • x) := by
  ext j
  have : nondimPressure ρ U L p t = fun y => (ρ * U ^ 2)⁻¹ * p (L / U * t) (L • y) := rfl
  simp only [grad, Pi.smul_apply, smul_eq_mul, this, pd_const_mul_comp_smul hL]
  ring

theorem vecLap_nondimVelocity (hU : U ≠ 0) (v : ℝ → (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) :
    vecLap (nondimVelocity U L v t) x = (L ^ 2 / U) • vecLap (v (L / U * t)) (L • x) := by
  ext i
  have h1 : (fun y => nondimVelocity U L v t y i) =
      fun y => U⁻¹ * (fun z => v (L / U * t) z i) (L • y) := by
    funext y; simp [nondimVelocity]
  have h2 : ∀ k, pd (fun y => nondimVelocity U L v t y i) k =
      fun x => (U⁻¹ * L) * pd (fun z => v (L / U * t) z i) k (L • x) := fun k => by
    rw [h1]; exact pd_const_mul_comp_smul_fun hL _ (fun z => v (L / U * t) z i) k
  simp only [vecLap, lap, Pi.smul_apply, smul_eq_mul, h2, pd_const_mul_comp_smul hL,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

end Scaled

/-! ### FL-11.1 -/

/-- The nondimensional momentum residual is `L/(ρU²)` times the dimensional one. -/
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
  rw [accel_nondimVelocity hL hU, grad_nondimPressure hL, vecLap_nondimVelocity hL hU]
  ext i
  simp only [reynoldsNumber, inv_div, nondimForce, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, smul_eq_mul]
  field_simp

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
  have hc : L / (ρ * U ^ 2) ≠ 0 := by positivity
  have hT : L / U ≠ 0 := div_ne_zero hL hU
  constructor
  · intro h
    refine ⟨fun t x => ?_, fun t x => ?_⟩
    · rw [← sub_eq_zero, nondim_residual hρ hU hL, sub_eq_zero.2 (h.momentum _ _), smul_zero]
    · rw [divergence_nondimVelocity hL, h.incompressible, mul_zero]
  · intro h
    refine ⟨fun t x => ?_, fun t x => ?_⟩
    · have key := nondim_residual (μ := μ) hρ hU hL v p g ((L / U)⁻¹ * t) (L⁻¹ • x)
      rw [sub_eq_zero.2 (h.momentum _ _)] at key
      have ht : L / U * ((L / U)⁻¹ * t) = t := by field_simp
      have hx : L • (L⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hL, one_smul]
      rw [ht, hx] at key
      exact sub_eq_zero.1 ((smul_eq_zero.1 key.symm).resolve_left hc)
    · have key := divergence_nondimVelocity (U := U) hL v ((L / U)⁻¹ * t) (L⁻¹ • x)
      rw [h.incompressible] at key
      have ht : L / U * ((L / U)⁻¹ * t) = t := by field_simp
      have hx : L • (L⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hL, one_smul]
      rw [ht, hx] at key
      have hUL : U⁻¹ * L ≠ 0 := mul_ne_zero (inv_ne_zero hU) hL
      exact ((mul_eq_zero.1 key.symm).resolve_left hUL)

/-! ### FL-11.2 and FL-11.3 -/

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
  rw [navierStokes_iff_nondimensional hρ₁ hU₁ hL₁, navierStokes_iff_nondimensional hρ₂ hU₂ hL₂,
    hRe, hv, hp, hg]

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
  have ht : ∀ t, (L₁ / U₁) / (L₂ / U₂) * (L₂ / U₂ * t) = L₁ / U₁ * t := fun t => by
    field_simp
  have hx : ∀ x : Fin n → ℝ, (L₁ / L₂) • (L₂ • x) = L₁ • x := fun x => by
    rw [smul_smul, div_mul_cancel₀ _ hL₂]
  refine (dynamic_similarity hρ₁ hU₁ hL₁ hρ₂ hU₂ hL₂ v _ p _ g _ hRe ?_ ?_ ?_).1 h
  · funext t x
    simp only [nondimVelocity, ht, hx, smul_smul]
    congr 1
    field_simp
  · funext t x
    simp only [nondimPressure, ht, hx, ← mul_assoc]
    congr 1
    field_simp
  · funext t x
    simp only [nondimForce, ht, hx, smul_smul]
    congr 1
    field_simp

end Coelestis.ContinuumMechanics
