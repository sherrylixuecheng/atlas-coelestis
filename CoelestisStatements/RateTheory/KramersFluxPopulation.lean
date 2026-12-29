import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import CoelestisStatements.ClassicalDynamics.Langevin
import CoelestisStatements.RateTheory.KramersEscape

/-!
# RT-08 · Kramers' rate as flux over population of the stationary barrier solution (statement)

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
  sorry

/-- The profile is `√(κ/π) (∫_{−∞}^0 + ∫_0^u)`; its derivative is `√(κ/π) e^{−κ u²}`. -/
theorem kramersBarrierProfile_hasDerivAt {γ β reactive : ℝ} (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) (u : ℝ) :
    HasDerivAt (kramersBarrierProfile γ β reactive)
      (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.exp (-kramersProfileWidth γ β reactive * u ^ 2)) u := by
  sorry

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
  sorry

/-- `0 ≤ ζ ≤ 1`. -/
theorem kramersBarrierProfile_mem_Icc {γ β reactive : ℝ} (hFriction : 0 < γ) (hβ : 0 < β)
    (hGrowing : 0 < reactive) (u : ℝ) :
    0 ≤ kramersBarrierProfile γ β reactive u ∧ kramersBarrierProfile γ β reactive u ≤ 1 := by
  sorry

/-- **RT-08.7a · Well-side boundary condition.** `ζ(u) → 1` as `u → +∞`. -/
theorem kramersBarrierProfile_tendsto_atTop {γ β reactive : ℝ} (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive) :
    Tendsto (kramersBarrierProfile γ β reactive) atTop (𝓝 1) := by
  sorry

/-- **RT-08.7b · Absorbing boundary condition beyond the barrier.** `ζ(u) → 0` as `u → −∞`. -/
theorem kramersBarrierProfile_tendsto_atBot (γ β reactive : ℝ) :
    Tendsto (kramersBarrierProfile γ β reactive) atBot (𝓝 0) := by
  sorry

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
  sorry

/-- **RT-08.6 · Kramers' barrier density is stationary.** For `γ, β, λ > 0` with
`λ(λ + γ) = ω_b²`, the full Kramers–Fokker–Planck operator (MD-06's `kramersOp`, mass one) of the
inverted-parabola barrier annihilates `ρ_b` at every phase-space point. -/
theorem kramersBarrierDensity_stationary (ωBarrier γ β ΔU reactive : ℝ) (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2) (q v : ℝ) :
    kramersOp 1 γ β (kramersBarrierPotential ωBarrier ΔU)
      (kramersBarrierDensity ωBarrier γ β ΔU reactive) q v = 0 := by
  sorry

/-! ### Flux and population -/

/-- The barrier current: `∫ v ρ_b(0, v) dv = e^{−βΔU} β⁻¹ √(κ/π) √(π/(κ + β/2))`. -/
theorem kramersBarrierFlux_density {ωBarrier γ β ΔU reactive : ℝ} (hFriction : 0 < γ)
    (hβ : 0 < β) (hGrowing : 0 < reactive) :
    kramersBarrierFlux (kramersBarrierDensity ωBarrier γ β ΔU reactive) =
      Real.exp (-(β * ΔU)) * (β⁻¹ * (Real.sqrt (kramersProfileWidth γ β reactive / Real.pi) *
        Real.sqrt (Real.pi / (kramersProfileWidth γ β reactive + β / 2)))) := by
  sorry

/-- The well population: `∫∫ ρ_w dq dv = 2π/(β ω_w)`. -/
theorem kramersPopulation_wellDensity {ωWell β : ℝ} (hWell : 0 < ωWell) (hβ : 0 < β) :
    kramersPopulation (kramersWellDensity ωWell β) = 2 * Real.pi / (β * ωWell) := by
  sorry

/-- **RT-08.8 · Flux over population.** For `ω_w, γ, β, λ > 0` and any normalization `C ≠ 0`
shared by the barrier and well densities, the current of `C ρ_b` through the barrier top divided
by the population of `C ρ_w` is `√(λ/(λ + γ)) (ω_w/2π) e^{−βΔU}`: the right side of RT-08.2's
`hFlux`. -/
theorem kramersFlux_div_population (ωWell ωBarrier γ β ΔU reactive C : ℝ) (hWell : 0 < ωWell)
    (hFriction : 0 < γ) (hβ : 0 < β) (hGrowing : 0 < reactive) (hC : C ≠ 0) :
    kramersBarrierFlux (fun q v => C * kramersBarrierDensity ωBarrier γ β ΔU reactive q v) /
        kramersPopulation (fun q v => C * kramersWellDensity ωWell β q v) =
      Real.sqrt (reactive / (reactive + γ)) * kramersThermalRate ωWell β ΔU := by
  sorry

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
      kramersEscapeRate ωWell ωBarrier γ β ΔU := by
  sorry

end Coelestis.RateTheory
