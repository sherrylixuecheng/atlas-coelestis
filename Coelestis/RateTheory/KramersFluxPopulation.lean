import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Coelestis.ClassicalDynamics.Langevin
import Coelestis.RateTheory.KramersEscape

/-!
# RT-08 · Kramers' rate as flux over population of the stationary barrier solution (proof)

**Theory.** Kramers (1940, §5) obtains the spatial-diffusion escape rate as the ratio of the
stationary probability current over the barrier to the population of the well. This module
computes both integrals and so derives the formula that RT-08.2 (`kramersEscapeRate_eq_of_flux`)
takes as its hypothesis `hFlux`:

  `j / n = √(λ/(λ + γ)) · (ω_w/2π) · e^{−βΔU}`,

and, with the growing root `λ(λ + γ) = ω_b²`, the Kramers rate `kramersEscapeRate`.

**Setting (mass one, `k_B T = 1/β`).** Underdamped Langevin dynamics with friction `γ > 0` per
unit mass and its Kramers (Klein–Kramers, Fokker–Planck) operator `kramersOp 1 γ β U` of MD-06.
The potential is modelled by its two quadratic expansions:

* near the barrier top, the inverted parabola `U_b(q) = ΔU − ω_b² q²/2`;
* near the well bottom, the parabola `U_w(q) = ω_w² q²/2` (energy zero at the bottom).

The **stationary barrier density** is Kramers' solution
`ρ_b(q, v) = e^{−β(v²/2 + U_b(q))} ζ(v − (λ + γ) q)` with the profile
`ζ(u) = √(κ/π) ∫_{−∞}^u e^{−κ s²} ds`, `κ = βλ/(2γ)`. The **quasi-equilibrium well density** is
`ρ_w(q, v) = e^{−β(v²/2 + U_w(q))}`. Both carry the same normalization constant `C`.

**What is proved.**

* RT-08.6 `kramersBarrierDensity_stationary`: `ρ_b` is annihilated by the full Kramers operator
  (Liouville part plus friction and noise) at every phase-space point. This closes the reduction
  of the equation for `ρ` to the equation for `ξ = ρ e^{βH}` that RT-08.4 leaves open.
* RT-08.7 `kramersBarrierProfile_tendsto_atTop` / `_atBot`: the quasi-stationary boundary
  conditions. `ζ → 1` as `u = v − (λ + γ) q → +∞` (towards the well, so `ρ_b` matches the
  equilibrium density there with the same constant `C`) and `ζ → 0` as `u → −∞` (absorption
  beyond the barrier).
* RT-08.8 `kramersFlux_div_population`: the current `j = ∫ v ρ_b(0, v) dv` through the barrier
  top divided by the population `n = ∫∫ ρ_w dq dv` is `√(λ/(λ + γ)) · kramersThermalRate`.
  This is exactly the right side of `hFlux`.
* RT-08.9 `kramersFlux_div_population_eq_escapeRate`: with the growing root, `j / n` equals
  `kramersEscapeRate`; RT-08.2 is applied with `hFlux` discharged.

**Explicit modelling inputs (not error-controlled here).** The two quadratic expansions of the
potential (high barrier, harmonic well and inverted-parabola barrier) are the model, encoded in
`kramersBarrierPotential` and `kramersWellPotential`. The population integral runs over the whole
phase plane with the harmonic well density, i.e. the well region is extended to `ℝ²` and the
barrier correction `ζ < 1` inside the well is neglected; both errors are exponentially small in
`βΔU` in the physics literature but no bound is proved here. The same `C` in both densities is
the matching condition justified by RT-08.7 but not derived from a global solution. The `γ = 0`
transition-state limit, low-friction energy diffusion and turnover are not covered.

**Proof sketch.** Stationarity: with `E = e^{−β(v²/2 + U_b)}` the Liouville part gives
`E ζ'(u) ((λ + γ) v − ω_b² q)` and the friction-noise part gives `E (−γ v ζ'(u) + γ ζ''(u)/β)`;
`γ ζ'' = −βλ u ζ'` and `λ(λ + γ) = ω_b²` make the sum vanish. Flux: integrate by parts,
`∫ v e^{−βv²/2} ζ(v) dv = β⁻¹ ∫ e^{−βv²/2} ζ'(v) dv = β⁻¹ √(κ/π) √(π/(κ + β/2))`, and
`κ/(κ + β/2) = λ/(λ + γ)`. Population: a product of two Gaussian integrals, `2π/(β ω_w)`.

Catalogue id RT-08 (proposed propositions RT-08.6–RT-08.9). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Filter Topology Set Coelestis.ClassicalDynamics

/-- The inverted-parabola barrier potential `U_b(q) = ΔU − ω_b² q²/2` (mass one, top at `q = 0`). -/
noncomputable def kramersBarrierPotential (ωBarrier ΔU q : ℝ) : ℝ :=
  ΔU - ωBarrier ^ 2 * q ^ 2 / 2

/-- The harmonic well potential `U_w(q) = ω_w² q²/2` (mass one, bottom at `q = 0`, energy zero). -/
noncomputable def kramersWellPotential (ωWell q : ℝ) : ℝ :=
  ωWell ^ 2 * q ^ 2 / 2

/-- The width `κ = βλ/(2γ)` of Kramers' barrier profile. -/
noncomputable def kramersProfileWidth (γ β reactive : ℝ) : ℝ :=
  β * reactive / (2 * γ)

/-- Kramers' barrier profile `ζ(u) = √(κ/π) ∫_{−∞}^u e^{−κ s²} ds` with `κ = βλ/(2γ)`. -/
noncomputable def kramersBarrierProfile (γ β reactive u : ℝ) : ℝ :=
  Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
    ∫ s in Iic u, Real.exp (-kramersProfileWidth γ β reactive * s ^ 2)

/-- Kramers' stationary barrier density `ρ_b(q, v) = e^{−β(v²/2 + U_b(q))} ζ(v − (λ + γ) q)`. -/
noncomputable def kramersBarrierDensity (ωBarrier γ β ΔU reactive q v : ℝ) : ℝ :=
  langevinGibbs 1 β (kramersBarrierPotential ωBarrier ΔU) q v *
    kramersBarrierProfile γ β reactive (v - (reactive + γ) * q)

/-- The quasi-equilibrium well density `ρ_w(q, v) = e^{−β(v²/2 + U_w(q))}`. -/
noncomputable def kramersWellDensity (ωWell β q v : ℝ) : ℝ :=
  langevinGibbs 1 β (kramersWellPotential ωWell) q v

/-- The probability current through the barrier top `q = 0`: `j = ∫ v ρ(0, v) dv`. -/
noncomputable def kramersBarrierFlux (ρ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ v, v * ρ 0 v

/-- The phase-space population `n = ∫∫ ρ(q, v) dq dv`. -/
noncomputable def kramersPopulation (ρ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, ρ z.1 z.2

/-! ### The profile -/

theorem kramersProfileWidth_pos {γ β reactive : ℝ} (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) : 0 < kramersProfileWidth γ β reactive := by
  unfold kramersProfileWidth
  positivity

private theorem gaussian_integrableOn {κ : ℝ} (hκ : 0 < κ) (s : Set ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-κ * x ^ 2)) s :=
  (integrable_exp_neg_mul_sq hκ).integrableOn

/-- The total mass of the Gaussian, normalized: `√(κ/π) · √(π/κ) = 1`. -/
private theorem sqrt_width_mul_sqrt {κ : ℝ} (hκ : 0 < κ) :
    Real.sqrt (κ / Real.pi) * Real.sqrt (Real.pi / κ) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  rw [show κ / Real.pi * (Real.pi / κ) = 1 by field_simp]
  exact Real.sqrt_one

/-- The profile is `√(κ/π) (∫_{−∞}^0 + ∫_0^u)`; its derivative is `√(κ/π) e^{−κ u²}`. -/
theorem kramersBarrierProfile_hasDerivAt {γ β reactive : ℝ} (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) (u : ℝ) :
    HasDerivAt (kramersBarrierProfile γ β reactive)
      (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.exp (-kramersProfileWidth γ β reactive * u ^ 2)) u := by
  set κ := kramersProfileWidth γ β reactive with hκdef
  have hκ : 0 < κ := kramersProfileWidth_pos hFriction hβ hGrowing
  have hsplit : kramersBarrierProfile γ β reactive = fun u =>
      Real.sqrt (κ / Real.pi) * ((∫ s in Iic (0 : ℝ), Real.exp (-κ * s ^ 2)) +
        ∫ s in (0 : ℝ)..u, Real.exp (-κ * s ^ 2)) := by
    funext u
    unfold kramersBarrierProfile
    rw [← hκdef, ← intervalIntegral.integral_Iic_sub_Iic (gaussian_integrableOn hκ _)
      (gaussian_integrableOn hκ _)]
    ring
  have hcont : Continuous fun s : ℝ => Real.exp (-κ * s ^ 2) := by fun_prop
  rw [hsplit]
  exact (((hcont.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add _).const_mul _

/-- The profile derivative solves Kramers' profile equation `γ ζ'' = −βλ u ζ'`. -/
theorem kramersBarrierProfile_deriv_hasDerivAt {γ β reactive : ℝ} (hFriction : 0 < γ)
    (u : ℝ) :
    HasDerivAt (fun s => Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.exp (-kramersProfileWidth γ β reactive * s ^ 2))
      (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        (Real.exp (-kramersProfileWidth γ β reactive * u ^ 2) *
          (-kramersProfileWidth γ β reactive * (2 * u)))) u ∧
    γ * (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        (Real.exp (-kramersProfileWidth γ β reactive * u ^ 2) *
          (-kramersProfileWidth γ β reactive * (2 * u)))) =
      -(β * reactive) * u * (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.exp (-kramersProfileWidth γ β reactive * u ^ 2)) := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_pow 2 u).const_mul (-kramersProfileWidth γ β reactive)).exp
    have h' := h.const_mul (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi))
    convert h' using 2
    push_cast
    ring
  · unfold kramersProfileWidth
    field_simp

/-- `0 ≤ ζ ≤ 1`. -/
theorem kramersBarrierProfile_mem_Icc {γ β reactive : ℝ} (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) (u : ℝ) :
    0 ≤ kramersBarrierProfile γ β reactive u ∧ kramersBarrierProfile γ β reactive u ≤ 1 := by
  set κ := kramersProfileWidth γ β reactive with hκdef
  have hκ : 0 < κ := kramersProfileWidth_pos hFriction hβ hGrowing
  have hnonneg : 0 ≤ ∫ s in Iic u, Real.exp (-κ * s ^ 2) :=
    setIntegral_nonneg measurableSet_Iic fun _ _ => (Real.exp_pos _).le
  have hle : (∫ s in Iic u, Real.exp (-κ * s ^ 2)) ≤ Real.sqrt (Real.pi / κ) := by
    rw [← integral_gaussian κ]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hκ)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  unfold kramersBarrierProfile
  rw [← hκdef]
  refine ⟨by positivity, ?_⟩
  calc Real.sqrt (κ / Real.pi) * ∫ s in Iic u, Real.exp (-κ * s ^ 2)
      ≤ Real.sqrt (κ / Real.pi) * Real.sqrt (Real.pi / κ) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
    _ = 1 := sqrt_width_mul_sqrt hκ

/-- **RT-08.7a · Well-side boundary condition.** `ζ(u) → 1` as `u → +∞`. -/
theorem kramersBarrierProfile_tendsto_atTop {γ β reactive : ℝ} (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive) :
    Tendsto (kramersBarrierProfile γ β reactive) atTop (𝓝 1) := by
  set κ := kramersProfileWidth γ β reactive with hκdef
  have hκ : 0 < κ := kramersProfileWidth_pos hFriction hβ hGrowing
  have hsplit : ∀ u, kramersBarrierProfile γ β reactive u =
      Real.sqrt (κ / Real.pi) * ((∫ s, Real.exp (-κ * s ^ 2)) -
        ∫ s in Ioi u, Real.exp (-κ * s ^ 2)) := by
    intro u
    unfold kramersBarrierProfile
    rw [← hκdef, ← intervalIntegral.integral_Iic_add_Ioi (gaussian_integrableOn hκ _)
      (gaussian_integrableOn hκ _)]
    ring
  have hlim : Tendsto (fun u => Real.sqrt (κ / Real.pi) * ((∫ s, Real.exp (-κ * s ^ 2)) -
      ∫ s in Ioi u, Real.exp (-κ * s ^ 2))) atTop
      (𝓝 (Real.sqrt (κ / Real.pi) * ((∫ s, Real.exp (-κ * s ^ 2)) - 0))) :=
    ((tendsto_integral_Ioi_zero tendsto_id).const_sub _).const_mul _
  have hval : Real.sqrt (κ / Real.pi) * ((∫ s, Real.exp (-κ * s ^ 2)) - 0) = 1 := by
    rw [sub_zero, integral_gaussian, sqrt_width_mul_sqrt hκ]
  rw [hval] at hlim
  exact hlim.congr fun u => (hsplit u).symm

/-- **RT-08.7b · Absorbing boundary condition beyond the barrier.** `ζ(u) → 0` as `u → −∞`. -/
theorem kramersBarrierProfile_tendsto_atBot (γ β reactive : ℝ) :
    Tendsto (kramersBarrierProfile γ β reactive) atBot (𝓝 0) := by
  have h := (tendsto_integral_Iic_zero (μ := volume)
    (f := fun s : ℝ => Real.exp (-kramersProfileWidth γ β reactive * s ^ 2))
    tendsto_id).const_mul (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi))
  rw [mul_zero] at h
  exact h

/-! ### Stationarity of the barrier density -/

/-- The full Kramers operator annihilates `e^{−β(v²/2 + U_b)} ζ(v − (λ + γ) q)` for any profile
solving `γ ζ'' = −βλ u ζ'`, when `λ(λ + γ) = ω_b²`. -/
theorem kramersOp_barrier_of_profile (ωBarrier γ β ΔU reactive : ℝ) (hβ : β ≠ 0)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2)
    (ζ ζ' ζ'' : ℝ → ℝ) (hζ : ∀ u, HasDerivAt ζ (ζ' u) u) (hζ' : ∀ u, HasDerivAt ζ' (ζ'' u) u)
    (hProfile : ∀ u, γ * ζ'' u = -(β * reactive) * u * ζ' u) (q v : ℝ) :
    kramersOp 1 γ β (kramersBarrierPotential ωBarrier ΔU)
      (fun q' v' => langevinGibbs 1 β (kramersBarrierPotential ωBarrier ΔU) q' v' *
        ζ (v' - (reactive + γ) * q')) q v = 0 := by
  have hρ : (fun q' v' => langevinGibbs 1 β (kramersBarrierPotential ωBarrier ΔU) q' v' *
        ζ (v' - (reactive + γ) * q')) = fun q' v' =>
      Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q' ^ 2 / 2))) *
        ζ (v' - (reactive + γ) * q') := by
    funext q' v'
    simp only [langevinGibbs, langevinHamiltonian, kramersBarrierPotential, mul_one]
  have hU : deriv (kramersBarrierPotential ωBarrier ΔU) q = -(ωBarrier ^ 2 * q) := by
    have h := (((hasDerivAt_pow 2 q).const_mul (ωBarrier ^ 2)).div_const 2).const_sub ΔU
    unfold kramersBarrierPotential
    rw [h.deriv]
    push_cast
    ring
  -- the Gibbs factor
  have hEq : HasDerivAt (fun q' => Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q' ^ 2 / 2))))
      (Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (β * ωBarrier ^ 2 * q)) q := by
    have h := (((((hasDerivAt_pow 2 q).const_mul (ωBarrier ^ 2)).div_const 2).const_sub ΔU).const_add
      (v ^ 2 / 2)).const_mul (-β)
    convert h.exp using 1
    push_cast
    ring
  have hEv : ∀ v', HasDerivAt
      (fun v'' => Real.exp (-β * (v'' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))))
      (Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v')) v' := by
    intro v'
    have h := (((hasDerivAt_pow 2 v').div_const 2).add_const
      (ΔU - ωBarrier ^ 2 * q ^ 2 / 2)).const_mul (-β)
    convert h.exp using 1
    push_cast
    ring
  -- the profile factor
  have hZq : HasDerivAt (fun q' => ζ (v - (reactive + γ) * q'))
      (ζ' (v - (reactive + γ) * q) * -((reactive + γ) * 1)) q :=
    (hζ _).comp q (((hasDerivAt_id' q).const_mul (reactive + γ)).const_sub v)
  have hZv : ∀ v', HasDerivAt (fun v'' => ζ (v'' - (reactive + γ) * q))
      (ζ' (v' - (reactive + γ) * q) * 1) v' :=
    fun v' => (hζ _).comp v' ((hasDerivAt_id' v').sub_const ((reactive + γ) * q))
  have hZ1v : HasDerivAt (fun v'' => ζ' (v'' - (reactive + γ) * q))
      (ζ'' (v - (reactive + γ) * q) * 1) v :=
    (hζ' _).comp v ((hasDerivAt_id' v).sub_const ((reactive + γ) * q))
  -- the density and its slices
  have hρq : HasDerivAt
      (fun q' => Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q' ^ 2 / 2))) *
        ζ (v - (reactive + γ) * q'))
      (Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (β * ωBarrier ^ 2 * q) *
          ζ (v - (reactive + γ) * q) +
        Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          (ζ' (v - (reactive + γ) * q) * -((reactive + γ) * 1))) q :=
    hEq.mul hZq
  have hρv : ∀ v', HasDerivAt
      (fun v'' => Real.exp (-β * (v'' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
        ζ (v'' - (reactive + γ) * q))
      (Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v') *
          ζ (v' - (reactive + γ) * q) +
        Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          (ζ' (v' - (reactive + γ) * q) * 1)) v' :=
    fun v' => (hEv v').mul (hZv v')
  have hdv : deriv (fun v'' => Real.exp (-β * (v'' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
        ζ (v'' - (reactive + γ) * q)) = fun v' =>
      Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v') *
          ζ (v' - (reactive + γ) * q) +
        Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          (ζ' (v' - (reactive + γ) * q) * 1) :=
    funext fun v' => (hρv v').deriv
  have hvρ : HasDerivAt
      (fun v'' => v'' * (Real.exp (-β * (v'' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
        ζ (v'' - (reactive + γ) * q)))
      (1 * (Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          ζ (v - (reactive + γ) * q)) +
        v * (Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v) *
            ζ (v - (reactive + γ) * q) +
          Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
            (ζ' (v - (reactive + γ) * q) * 1))) v :=
    (hasDerivAt_id' v).mul (hρv v)
  have hρvv : HasDerivAt
      (fun v' => Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v') *
          ζ (v' - (reactive + γ) * q) +
        Real.exp (-β * (v' ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          (ζ' (v' - (reactive + γ) * q) * 1))
      ((Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v) * (-β * v) +
            Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * 1)) *
          ζ (v - (reactive + γ) * q) +
        Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v) *
          (ζ' (v - (reactive + γ) * q) * 1) +
      (Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * (-β * v) *
          (ζ' (v - (reactive + γ) * q) * 1) +
        Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
          (ζ'' (v - (reactive + γ) * q) * 1 * 1))) v :=
    (((hEv v).mul ((hasDerivAt_id' v).const_mul (-β))).mul (hZv v)).add
      ((hEv v).mul (hZ1v.mul_const 1))
  rw [hρ]
  unfold kramersOp
  beta_reduce
  rw [hU, hρq.deriv, hvρ.deriv, hdv, hρvv.deriv]
  have hγζ : γ * β⁻¹ * ζ'' (v - (reactive + γ) * q) =
      -reactive * (v - (reactive + γ) * q) * ζ' (v - (reactive + γ) * q) := by
    rw [mul_right_comm, hProfile]
    field_simp
  have hββ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ
  linear_combination
    Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) * hγζ +
    Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
      ζ' (v - (reactive + γ) * q) * q * hCharacteristic +
    γ * Real.exp (-β * (v ^ 2 / 2 + (ΔU - ωBarrier ^ 2 * q ^ 2 / 2))) *
      (β * v ^ 2 * ζ (v - (reactive + γ) * q) - 2 * v * ζ' (v - (reactive + γ) * q) -
        ζ (v - (reactive + γ) * q)) * hββ

/-- **RT-08.6 · Kramers' barrier density is stationary.** For `γ, β, λ > 0` with
`λ(λ + γ) = ω_b²`, the full Kramers–Fokker–Planck operator (MD-06's `kramersOp`, mass one) of the
inverted-parabola barrier annihilates `ρ_b` at every phase-space point. -/
theorem kramersBarrierDensity_stationary (ωBarrier γ β ΔU reactive : ℝ) (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2) (q v : ℝ) :
    kramersOp 1 γ β (kramersBarrierPotential ωBarrier ΔU)
      (kramersBarrierDensity ωBarrier γ β ΔU reactive) q v = 0 :=
  kramersOp_barrier_of_profile ωBarrier γ β ΔU reactive hβ.ne' hCharacteristic
    (kramersBarrierProfile γ β reactive) _ _
    (kramersBarrierProfile_hasDerivAt hFriction hβ hGrowing)
    (fun u => (kramersBarrierProfile_deriv_hasDerivAt (β := β) (reactive := reactive)
      hFriction u).1)
    (fun u => (kramersBarrierProfile_deriv_hasDerivAt (β := β) (reactive := reactive)
      hFriction u).2) q v

/-! ### Flux and population -/

private theorem exp_mul_exp_gaussian (a b x : ℝ) :
    Real.exp (-a * x ^ 2) * Real.exp (-b * x ^ 2) = Real.exp (-(a + b) * x ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The barrier current: `∫ v ρ_b(0, v) dv = e^{−βΔU} β⁻¹ √(κ/π) √(π/(κ + β/2))`. -/
theorem kramersBarrierFlux_density {ωBarrier γ β ΔU reactive : ℝ} (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive) :
    kramersBarrierFlux (kramersBarrierDensity ωBarrier γ β ΔU reactive) =
      Real.exp (-(β * ΔU)) * (β⁻¹ * (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.sqrt (Real.pi / (kramersProfileWidth γ β reactive + β / 2)))) := by
  set κ := kramersProfileWidth γ β reactive with hκdef
  have hκ : 0 < κ := kramersProfileWidth_pos hFriction hβ hGrowing
  set ζ := kramersBarrierProfile γ β reactive with hζdef
  set c := Real.sqrt (κ / Real.pi) with hcdef
  have hζd : ∀ x, HasDerivAt ζ (c * Real.exp (-κ * x ^ 2)) x :=
    kramersBarrierProfile_hasDerivAt hFriction hβ hGrowing
  have hζcont : Continuous ζ := continuous_iff_continuousAt.2 fun x => (hζd x).continuousAt
  have hζbound : ∀ᵐ x ∂(volume : Measure ℝ), ‖ζ x‖ ≤ 1 := Eventually.of_forall fun x => by
    obtain ⟨h0, h1⟩ := kramersBarrierProfile_mem_Icc hFriction hβ hGrowing x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- the integrand at the barrier top
  have hslice : ∀ v, v * kramersBarrierDensity ωBarrier γ β ΔU reactive 0 v =
      Real.exp (-(β * ΔU)) * (ζ v * (v * Real.exp (-(β / 2) * v ^ 2))) := by
    intro v
    have hE : langevinGibbs 1 β (kramersBarrierPotential ωBarrier ΔU) 0 v =
        Real.exp (-(β * ΔU)) * Real.exp (-(β / 2) * v ^ 2) := by
      simp only [langevinGibbs, langevinHamiltonian, kramersBarrierPotential]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [kramersBarrierDensity, hE, mul_zero, sub_zero]
    ring
  -- integration by parts against w(x) = −β⁻¹ e^{−βx²/2}
  have hw : ∀ x, HasDerivAt (fun x => -β⁻¹ * Real.exp (-(β / 2) * x ^ 2))
      (x * Real.exp (-(β / 2) * x ^ 2)) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).const_mul (-(β / 2))).exp).const_mul (-β⁻¹)
    convert h using 1
    push_cast
    field_simp
  have hint1 : Integrable (fun x => ζ x * (x * Real.exp (-(β / 2) * x ^ 2))) :=
    (integrable_mul_exp_neg_mul_sq (by positivity : 0 < β / 2)).bdd_mul
      hζcont.aestronglyMeasurable hζbound
  have hint2 : Integrable (fun x => c * Real.exp (-κ * x ^ 2) *
      (-β⁻¹ * Real.exp (-(β / 2) * x ^ 2))) := by
    have h := (integrable_exp_neg_mul_sq (by positivity : 0 < κ + β / 2)).const_mul (-(c * β⁻¹))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← exp_mul_exp_gaussian]
    ring
  have hint3 : Integrable (fun x => ζ x * (-β⁻¹ * Real.exp (-(β / 2) * x ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < β / 2)).const_mul (-β⁻¹)).bdd_mul
      hζcont.aestronglyMeasurable hζbound
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := ζ) (u' := fun x => c * Real.exp (-κ * x ^ 2))
    (v := fun x => -β⁻¹ * Real.exp (-(β / 2) * x ^ 2))
    (v' := fun x => x * Real.exp (-(β / 2) * x ^ 2))
    (fun x _ => hζd x) (fun x _ => hw x) hint1 hint2 hint3
  have hgauss : (∫ x, c * Real.exp (-κ * x ^ 2) * (-β⁻¹ * Real.exp (-(β / 2) * x ^ 2))) =
      -(c * β⁻¹) * Real.sqrt (Real.pi / (κ + β / 2)) := by
    rw [← integral_gaussian, ← integral_const_mul]
    congr 1
    funext x
    rw [← exp_mul_exp_gaussian]
    ring
  unfold kramersBarrierFlux
  simp_rw [hslice]
  rw [integral_const_mul, hparts, hgauss]
  ring

/-- The well population: `∫∫ ρ_w dq dv = 2π/(β ω_w)`. -/
theorem kramersPopulation_wellDensity {ωWell β : ℝ} (hWell : 0 < ωWell) (hβ : 0 < β) :
    kramersPopulation (kramersWellDensity ωWell β) = 2 * Real.pi / (β * ωWell) := by
  have hfac : ∀ z : ℝ × ℝ, kramersWellDensity ωWell β z.1 z.2 =
      Real.exp (-(β * ωWell ^ 2 / 2) * z.1 ^ 2) * Real.exp (-(β / 2) * z.2 ^ 2) := by
    intro z
    simp only [kramersWellDensity, langevinGibbs, langevinHamiltonian, kramersWellPotential]
    rw [← Real.exp_add]
    congr 1
    ring
  unfold kramersPopulation
  simp_rw [hfac]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (fun q : ℝ => Real.exp (-(β * ωWell ^ 2 / 2) * q ^ 2))
      (fun v : ℝ => Real.exp (-(β / 2) * v ^ 2)), integral_gaussian, integral_gaussian,
    ← Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  field_simp

/-- **RT-08.8 · Flux over population.** For `ω_w, γ, β, λ > 0` and any normalization `C ≠ 0`
shared by the barrier and well densities, the current of `C ρ_b` through the barrier top divided
by the population of `C ρ_w` is `√(λ/(λ + γ)) (ω_w/2π) e^{−βΔU}`: the right side of RT-08.2's
`hFlux`. -/
theorem kramersFlux_div_population (ωWell ωBarrier γ β ΔU reactive C : ℝ) (hWell : 0 < ωWell)
    (hFriction : 0 < γ) (hβ : 0 < β) (hGrowing : 0 < reactive) (hC : C ≠ 0) :
    kramersBarrierFlux (fun q v => C * kramersBarrierDensity ωBarrier γ β ΔU reactive q v) /
        kramersPopulation (fun q v => C * kramersWellDensity ωWell β q v) =
      Real.sqrt (reactive / (reactive + γ)) * kramersThermalRate ωWell β ΔU := by
  have hflux : kramersBarrierFlux
      (fun q v => C * kramersBarrierDensity ωBarrier γ β ΔU reactive q v) =
      C * kramersBarrierFlux (kramersBarrierDensity ωBarrier γ β ΔU reactive) := by
    unfold kramersBarrierFlux
    rw [← integral_const_mul]
    congr 1
    funext v
    ring
  have hpop : kramersPopulation (fun q v => C * kramersWellDensity ωWell β q v) =
      C * kramersPopulation (kramersWellDensity ωWell β) := by
    unfold kramersPopulation
    rw [← integral_const_mul]
  have hκ := kramersProfileWidth_pos hFriction hβ hGrowing
  have hratio : Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
      Real.sqrt (Real.pi / (kramersProfileWidth γ β reactive + β / 2)) =
      Real.sqrt (reactive / (reactive + γ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    unfold kramersProfileWidth
    field_simp
  rw [hflux, hpop, kramersBarrierFlux_density hFriction hβ hGrowing,
    kramersPopulation_wellDensity hWell hβ, hratio, kramersThermalRate]
  field_simp

/-- **RT-08.9 · Kramers' rate from flux over population.** With the growing root
`λ(λ + γ) = ω_b²` of the linearized barrier, the flux-over-population ratio of RT-08.8 is
`kramersEscapeRate`. This is RT-08.2 with its hypothesis `hFlux` derived from the stationary barrier
solution (RT-08.6) and the quasi-equilibrium well normalization. -/
theorem kramersFlux_div_population_eq_escapeRate (ωWell ωBarrier γ β ΔU reactive C : ℝ)
    (hWell : 0 < ωWell) (hBarrier : 0 < ωBarrier) (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2)
    (hC : C ≠ 0) :
    kramersBarrierFlux (fun q v => C * kramersBarrierDensity ωBarrier γ β ΔU reactive q v) /
        kramersPopulation (fun q v => C * kramersWellDensity ωWell β q v) =
      kramersEscapeRate ωWell ωBarrier γ β ΔU :=
  kramersEscapeRate_eq_of_flux ωWell ωBarrier γ β ΔU reactive _ hBarrier hFriction.le hGrowing
    hCharacteristic
    (kramersFlux_div_population ωWell ωBarrier γ β ΔU reactive C hWell hFriction hβ hGrowing hC)

end Coelestis.RateTheory
