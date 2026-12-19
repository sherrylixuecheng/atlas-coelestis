import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PS-109 · Derjaguin approximation for paraboloidal surfaces (statement)

**Theory.** The Derjaguin approximation expresses the force between two curved bodies through the
interaction energy per unit area `W(h)` of two parallel flat plates at separation `h`. Near the
point of closest approach the two surfaces are replaced by coaxial paraboloids, so that the local
gap at distance `r` from the common axis is

  `h(r) = D + r²/(2 R_eff)`,

with `D` the closest separation. Each annulus `[r, r + dr]` is treated as a pair of flat plates,
contributing `f(h(r)) · 2πr dr` with `f = −W'` the force per unit area. Then

  `F(D) = ∫₀^∞ f(h(r)) 2πr dr = 2π R_eff ∫_D^∞ f(h) dh = 2π R_eff W(D)`

by the substitution `h = D + r²/(2R_eff)`, `dh = r dr / R_eff`. For two paraboloids this is an
exact identity, not an approximation; the approximation in the physical statement is only the
replacement of real surfaces (spheres) by their osculating paraboloids and of the interaction by
local plate–plate contributions. For two spheres of radii `R₁`, `R₂`,
`1/R_eff = 1/R₁ + 1/R₂`, i.e. `R_eff = R₁R₂/(R₁+R₂)`; for a sphere of radius `R` and a plane,
`R_eff = R` (the limit `R₂ → ∞`).

**Setting.** All quantities are real. `paraboloidGap D R r = D + r²/(2R)`;
`derjaguinForce f D R = ∫_{r ∈ (0,∞)} f(paraboloidGap D R r) · 2πr dr` (a Mathlib Bochner set
integral, which is `0` if the integrand is not integrable); `sphereSphereReff R₁ R₂ = R₁R₂/(R₁+R₂)`.
Assumptions, all explicit hypotheses:

* `R_eff > 0` (and `R₁, R₂ > 0` for spheres);
* `hForce`: `W` has derivative `−f(h)` at every `h ≥ D` (the plate–plate force per area is minus
  the derivative of the energy per area);
* `hIntegrable`: `f` is Lebesgue integrable on `(D, ∞)`;
* `hDecay`: `W(h) → 0` as `h → ∞` (energy measured from infinite separation).

No sign, monotonicity or functional form of `W` is assumed; `D` may be any real number (only
`h ≥ D` enters).

The statements are:

* `paraboloidGap_image_Ioi` (PS-109.1): the gap maps `r ∈ (0, ∞)` onto `h ∈ (D, ∞)`.
* `derjaguinForce_eq_integral` (PS-109.2): for every `f`, `F(D) = 2πR_eff ∫_{(D,∞)} f`.
* `integrableOn_derjaguin_iff` (PS-109.3): the force integrand is integrable over `r > 0` iff
  `f` is integrable over `(D, ∞)` (so `hIntegrable` is exactly convergence of the force integral).
* `derjaguinForce_eq` (PS-109.4): `F(D) = 2π R_eff W(D)`.
* `sphereSphere_gap_eq` (PS-109.5): `D + r²/(2R₁) + r²/(2R₂)` is the paraboloidal gap with
  `R_eff = R₁R₂/(R₁+R₂)`.
* `derjaguinForce_sphereSphere` (PS-109.6): sphere–sphere force `2π R₁R₂/(R₁+R₂) · W(D)`.
* `derjaguinForce_spherePlane` (PS-109.7): sphere–plane force `2π R W(D)`.
* `sphereSphereReff_tendsto_plane` (PS-109.8): `R₁R₂/(R₁+R₂) → R₁` as `R₂ → ∞`.

**Not covered here.** The spheres are used only in their paraboloidal (second-order) form: the
exact sphere geometry `h(r) = D + R₁ + R₂ − √(R₁² − r²) − √(R₂² − r²)` on `r ≤ min R₁ R₂`, the
error of the paraboloid replacement (validity when the interaction range is small compared with
`R_eff`), and the justification of the local plate–plate (proximity force) assumption are not
treated. Crossed cylinders and general curved surfaces (`R_eff` from principal curvatures), the
energy version `U(D) = 2πR_eff ∫_D^∞ W`, and specific laws (van der Waals sphere–plane
`−AR/(6D²)`, DLVO sphere–sphere forces, PS-09) are not included.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/Derjaguin.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-109
(propositions PS-109.1–PS-109.8).
-/

namespace Coelestis.SoftMatter

open Real Set Filter Topology MeasureTheory

/-- The gap between two coaxial paraboloidal surfaces at radial distance `r` from the axis:
`h(r) = D + r²/(2 R_eff)`, with closest-approach distance `D` and effective radius `R_eff`. -/
noncomputable def paraboloidGap (D Reff r : ℝ) : ℝ :=
  D + r ^ 2 / (2 * Reff)

/-- The Derjaguin force: the force per unit area `f` between parallel flat plates, evaluated at the
local gap and summed over annuli, `F(D) = ∫₀^∞ f(h(r)) 2πr dr` (a Bochner integral over `(0, ∞)`). -/
noncomputable def derjaguinForce (f : ℝ → ℝ) (D Reff : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), f (paraboloidGap D Reff r) * (2 * π * r)

/-- The effective radius of two spheres of radii `R₁`, `R₂`: `R₁R₂/(R₁ + R₂)`. -/
noncomputable def sphereSphereReff (R₁ R₂ : ℝ) : ℝ :=
  R₁ * R₂ / (R₁ + R₂)

/-- PS-109.1: the gap maps the radial half-line `(0, ∞)` onto `(D, ∞)`. -/
theorem paraboloidGap_image_Ioi (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    paraboloidGap D Reff '' Ioi 0 = Ioi D := by
  sorry

/-- PS-109.2: change of variables. For every `f`, with no integrability assumption,
`F(D) = 2π R_eff ∫_{(D,∞)} f(h) dh`. -/
theorem derjaguinForce_eq_integral (f : ℝ → ℝ) (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    derjaguinForce f D Reff = 2 * π * Reff * ∫ h in Ioi D, f h := by
  sorry

/-- PS-109.3: the force integral converges (is Lebesgue integrable over `r > 0`) exactly when the
plate–plate force per area `f` is integrable over `(D, ∞)`. -/
theorem integrableOn_derjaguin_iff (f : ℝ → ℝ) (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    IntegrableOn (fun r => f (paraboloidGap D Reff r) * (2 * π * r)) (Ioi 0) ↔
      IntegrableOn f (Ioi D) := by
  sorry

/-- PS-109.4: **Derjaguin approximation, exact for paraboloids.** If the interaction energy per unit
area `W` has derivative `−f` on `[D, ∞)` (so `f` is the force per area), `f` is integrable on
`(D, ∞)` and `W(h) → 0` as `h → ∞`, then `F(D) = 2π R_eff W(D)`. -/
theorem derjaguinForce_eq (f W : ℝ → ℝ) {D Reff : ℝ} (hR : 0 < Reff)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    derjaguinForce f D Reff = 2 * π * Reff * W D := by
  sorry

/-- PS-109.5: two spheres of radii `R₁`, `R₂` in their paraboloidal (osculating) form,
`h(r) = D + r²/(2R₁) + r²/(2R₂)`, have the paraboloidal gap with `R_eff = R₁R₂/(R₁+R₂)`. -/
theorem sphereSphere_gap_eq (D r : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    D + r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂) = paraboloidGap D (sphereSphereReff R₁ R₂) r := by
  sorry

/-- PS-109.6: Derjaguin force between two spheres (paraboloidal form):
`F(D) = 2π R₁R₂/(R₁+R₂) · W(D)`. -/
theorem derjaguinForce_sphereSphere (f W : ℝ → ℝ) {D R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), f (D + r ^ 2 / (2 * R₁) + r ^ 2 / (2 * R₂)) * (2 * π * r) =
      2 * π * sphereSphereReff R₁ R₂ * W D := by
  sorry

/-- PS-109.7: Derjaguin force between a sphere of radius `R` (paraboloidal form) and a flat plane:
`F(D) = 2π R W(D)`. -/
theorem derjaguinForce_spherePlane (f W : ℝ → ℝ) {D R : ℝ} (hR : 0 < R)
    (hForce : ∀ h ∈ Ici D, HasDerivAt W (-f h) h) (hIntegrable : IntegrableOn f (Ioi D))
    (hDecay : Tendsto W atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), f (D + r ^ 2 / (2 * R)) * (2 * π * r) = 2 * π * R * W D := by
  sorry

/-- PS-109.8: the sphere–plane radius is the plane limit of the sphere–sphere one:
`R₁R₂/(R₁+R₂) → R₁` as `R₂ → ∞`. -/
theorem sphereSphereReff_tendsto_plane (R₁ : ℝ) :
    Tendsto (fun R₂ => sphereSphereReff R₁ R₂) atTop (𝓝 R₁) := by
  sorry

/-- Proof auxiliary · Radial derivative of the paraboloidal gap. -/
theorem paraboloidGap_hasDerivAt (D Reff r : ℝ) :
    HasDerivAt (paraboloidGap D Reff) (r / Reff) r := by
  sorry

/-- Proof auxiliary · A positive effective radius gives an injective gap on positive radii. -/
theorem paraboloidGap_injOn (D : ℝ) {Reff : ℝ} (hR : 0 < Reff) :
    InjOn (paraboloidGap D Reff) (Ioi 0) := by
  sorry

end Coelestis.SoftMatter
