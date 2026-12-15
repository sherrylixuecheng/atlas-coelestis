import CoelestisStatements.DefectsDiffusion.DiffusionSolutions
import CoelestisStatements.ChemicalEngineering.Fick

/-!
# EC-16 · Cottrell equation: diffusion-limited current after a potential step (statement)

**Theory.** A planar electrode of area `A` sits at `x = 0` in a solution occupying `x > 0`. The
solution initially holds one electroactive species at the uniform bulk concentration `c*`. At
`t = 0` the potential is stepped far enough that the species is consumed instantly at the
surface, so its surface concentration is zero for all `t > 0`. Transport is by linear diffusion
only (Fick's second law `∂c/∂t = D ∂²c/∂x²`, constant `D > 0`). The concentration profile is

  `c(t, x) = c* · erf(x / (2√(D t)))`,

and the current carried by the `n`-electron reaction is `n F A` times the diffusive flux of the
species into the electrode, `i = −n F A J(t, 0)` with Fick's first law `J = −D ∂c/∂x`. This gives
Cottrell's equation (Cottrell 1903)

  `i(t) = n F A c* √D / √(π t)`,

the current density `n F c* √(D/(π t))` for `A = 1`.

**Results.**
* EC-16.1 `cottrell_diffusion_equation`: for `D > 0`, `t > 0` the profile is `C²` in `x` and
  satisfies Fick's second law at every point `(t, x)`.
* EC-16.2 `cottrell_surface`: the boundary condition `c(t, 0) = 0`.
* EC-16.3 `cottrell_tendsto_bulk`: `c(t, x) → c*` as `x → ∞` at every `t > 0` (bulk far away).
* EC-16.4 `cottrell_tendsto_initial`: `c(t, x) → c*` as `t → 0⁺` at every `x > 0` (initial
  condition).
* EC-16.5 `cottrell_surface_gradient`: the surface gradient is `∂c/∂x(t, 0) = c*/√(π D t)`.
* EC-16.6 `cottrell_current`: the Cottrell equation
  `−n F A · J(t, 0) = n F A c* √D / √(π t)`, where `J` is CE-06/DD-07's Fick flux
  `intrinsicFlux (fun _ => D) (c t)`.

**Setting and assumptions.** One space dimension; `D > 0` and `t > 0` are explicit hypotheses;
`n`, `F`, `A`, `c*` are arbitrary reals (physically `n > 0`, `F` the Faraday constant, `A > 0`,
`c* ≥ 0`). The sign convention makes a reduction current of a species that is consumed at the
electrode positive. The PDE is stated pointwise (`HasDerivAt` in `t`, `deriv (deriv ·)` in `x`)
on the whole line `x ∈ ℝ`, which contains the physical domain `x > 0`. The error function and the
profile are those of DD-06: `cottrellProfile c* D t x` is DD-06's diffusion-couple profile with
`c₁ = −c*`, `c₂ = c*` (an odd reflection about the electrode), restricted to `x ≥ 0`.

**Not covered.** Uniqueness of the solution of the initial–boundary-value problem (it needs a
growth or boundedness condition and is not proved here), so the statement is that the erf
profile *is a* solution with the right boundary and initial behaviour and that its surface flux
gives Cottrell's current; migration and convection; finite cells (thin-layer cells),
spherical, cylindrical or microdisk electrodes; kinetically limited or reversible steps to a
non-zero surface concentration; double-layer charging current.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electrochemistry/Cottrell.lean` under the same names.

Catalogue id: EC-16.
-/

namespace Coelestis.Electrochemistry

set_option autoImplicit false

open Real Filter Topology Coelestis.DefectsDiffusion

/-- The Cottrell concentration profile `c(t, x) = c* · erf(x / (2√(D t)))` after a potential
step to zero surface concentration, with DD-06's error function. -/
noncomputable def cottrellProfile (cStar D t x : ℝ) : ℝ :=
  cStar * erf (x / (2 * Real.sqrt (D * t)))

/-- EC-16.1 (Fick's second law). For `D > 0`, `t > 0` the Cottrell profile is `C²` in `x` and
`∂c/∂t = D ∂²c/∂x²` at every `x`. -/
theorem cottrell_diffusion_equation {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (cottrellProfile cStar D t) ∧
      HasDerivAt (fun s => cottrellProfile cStar D s x)
        (D * deriv (deriv (cottrellProfile cStar D t)) x) t := by
  sorry

/-- EC-16.2 (boundary condition). The surface concentration is zero: `c(t, 0) = 0`. -/
theorem cottrell_surface (cStar D t : ℝ) : cottrellProfile cStar D t 0 = 0 := by
  sorry

/-- EC-16.3 (bulk). Far from the electrode the concentration tends to the bulk value:
`c(t, x) → c*` as `x → ∞`, for `D > 0`, `t > 0`. -/
theorem cottrell_tendsto_bulk {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (cottrellProfile cStar D t) atTop (𝓝 cStar) := by
  sorry

/-- EC-16.4 (initial condition). At every point `x > 0` of the solution the concentration tends
to the bulk value as `t → 0⁺`. -/
theorem cottrell_tendsto_initial {cStar D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => cottrellProfile cStar D t x) (𝓝[>] 0) (𝓝 cStar) := by
  sorry

/-- EC-16.5 (surface gradient). `∂c/∂x(t, 0) = c* / √(π D t)` for `D > 0`, `t > 0`. -/
theorem cottrell_surface_gradient {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (cottrellProfile cStar D t) (cStar / Real.sqrt (π * D * t)) 0 := by
  sorry

/-- EC-16.6 (Cottrell equation). The current `i = −n F A J(t, 0)`, with `J = −D ∂c/∂x` Fick's
flux (CE-06/DD-07 `intrinsicFlux`) at the electrode, is `i(t) = n F A c* √D / √(π t)`. -/
theorem cottrell_current (n F A : ℝ) {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    -(n * F * A) * intrinsicFlux (fun _ => D) (cottrellProfile cStar D t) 0 =
      n * F * A * cStar * Real.sqrt D / Real.sqrt (π * t) := by
  sorry

end Coelestis.Electrochemistry
