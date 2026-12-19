import Coelestis.DefectsDiffusion.DiffusionSolutions
import Coelestis.ChemicalEngineering.Fick

/-!
# EC-16 · Cottrell equation: diffusion-limited current after a potential step (proof)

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

Proofs of the statements in `CoelestisStatements/Electrochemistry/Cottrell.lean`, under the same
names.

**Proof sketch.** `cottrellProfile c* D t` equals DD-06's `diffusionCoupleProfile (−c*) c* D t`
(the mean `(c₁ + c₂)/2` vanishes and the half-jump is `c*`), so EC-16.1, EC-16.3 and EC-16.4 are
DD-06's `diffusionCouple_diffusion_equation`, `diffusionCouple_tendsto_atTop` and
`diffusionCouple_tendsto_initial_pos`. EC-16.2 is `erf 0 = 0` (an integral over `[0, 0]`). The
`x`-derivative of the couple is DD-06's thin-film profile with `M = c*`, whose value at `x = 0` is
`c*/√(π D t)` (EC-16.5). Then `−n F A · (−D · c*/√(π D t))` and `√(π D t) = √D · √(π t)` give
EC-16.6.

Catalogue id: EC-16.
-/

namespace Coelestis.Electrochemistry

set_option autoImplicit false

open Real Filter Topology Coelestis.DefectsDiffusion

/-- The Cottrell concentration profile `c(t, x) = c* · erf(x / (2√(D t)))` after a potential
step to zero surface concentration, with DD-06's error function. -/
noncomputable def cottrellProfile (cStar D t x : ℝ) : ℝ :=
  cStar * erf (x / (2 * Real.sqrt (D * t)))

/-- The Cottrell profile is DD-06's diffusion couple with `c₁ = −c*`, `c₂ = c*`. -/
private lemma cottrellProfile_eq_couple (cStar D t : ℝ) :
    cottrellProfile cStar D t = diffusionCoupleProfile (-cStar) cStar D t := by
  funext x; simp only [cottrellProfile, diffusionCoupleProfile]; ring

theorem cottrell_diffusion_equation {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (cottrellProfile cStar D t) ∧
      HasDerivAt (fun s => cottrellProfile cStar D s x)
        (D * deriv (deriv (cottrellProfile cStar D t)) x) t := by
  have e : (fun s => cottrellProfile cStar D s x) =
      fun s => diffusionCoupleProfile (-cStar) cStar D s x := by
    funext s; rw [cottrellProfile_eq_couple]
  rw [e, cottrellProfile_eq_couple]
  exact diffusionCouple_diffusion_equation hD ht x

theorem cottrell_surface (cStar D t : ℝ) : cottrellProfile cStar D t 0 = 0 := by
  simp [cottrellProfile, erf]

theorem cottrell_tendsto_bulk {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (cottrellProfile cStar D t) atTop (𝓝 cStar) := by
  rw [cottrellProfile_eq_couple]
  exact diffusionCouple_tendsto_atTop hD ht

theorem cottrell_tendsto_initial {cStar D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => cottrellProfile cStar D t x) (𝓝[>] 0) (𝓝 cStar) := by
  have e : (fun t => cottrellProfile cStar D t x) =
      fun t => diffusionCoupleProfile (-cStar) cStar D t x := by
    funext s; rw [cottrellProfile_eq_couple]
  rw [e]
  exact diffusionCouple_tendsto_initial_pos hD hx

theorem cottrell_surface_gradient {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (cottrellProfile cStar D t) (cStar / Real.sqrt (π * D * t)) 0 := by
  rw [cottrellProfile_eq_couple]
  convert diffusionCoupleProfile_hasDerivAt_x (c₁ := -cStar) (c₂ := cStar) hD ht 0 using 1
  simp only [thinFilmProfile]
  simp

theorem cottrell_current (n F A : ℝ) {cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    -(n * F * A) * intrinsicFlux (fun _ => D) (cottrellProfile cStar D t) 0 =
      n * F * A * cStar * Real.sqrt D / Real.sqrt (π * t) := by
  rw [intrinsicFlux, (cottrell_surface_gradient hD ht).deriv]
  have hpt : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr (by positivity)
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hs : Real.sqrt (π * D * t) = Real.sqrt D * Real.sqrt (π * t) := by
    rw [← Real.sqrt_mul hD.le]; congr 1; ring
  rw [hs]
  field_simp
  rw [Real.sq_sqrt hD.le]
  ring

end Coelestis.Electrochemistry
