import CoelestisStatements.DefectsDiffusion.DiffusionSolutions
import CoelestisStatements.ChemicalEngineering.Fick

/-!
# EC-18 · Sand equation for the chronopotentiometric transition time (statement)

**Theory.** A planar electrode sits at `x = 0` in a solution occupying `x > 0`. The solution
initially holds one electroactive species at the uniform bulk concentration `c*`. From `t = 0` a
constant current density `i` is forced through the electrode, and the `n`-electron reaction
consumes the species at the surface. Transport is by semi-infinite linear diffusion only (no
migration, no convection): Fick's second law `∂c/∂t = D ∂²c/∂x²` with constant `D > 0`. Faraday's
law fixes the molar flux into the electrode, `D ∂c/∂x(t, 0) = j` with `j = i/(n F)`. The
solution (Sand 1901) is

  `c(t, x) = c* − 2 j √(t/(π D)) · exp(−x²/(4 D t)) + (j x / D) · erfc(x / (2√(D t)))`,

with `erfc = 1 − erf`. Its surface value falls as `√t`,

  `c(t, 0) = c* − 2 i √t / (n F √(π D))`,

and reaches zero at the transition time `τ` given by Sand's equation

  `i √τ = n F c* √(π D) / 2`,   i.e.   `τ = π D (n F c*)² / (4 i²)`.

**Results.**
* EC-18.1 `sand_diffusion_equation`: for `D > 0`, `t > 0` the profile is `C²` in `x` and
  satisfies Fick's second law at every point `(t, x)`.
* EC-18.2 `sand_flux_boundary`: the constant-flux boundary condition `D ∂c/∂x(t, 0) = i/(n F)`;
  equivalently, with CE-06/DD-07's Fick flux `J = intrinsicFlux (fun _ => D) (c t)`, the current
  density carried by the species is `−n F J(t, 0) = i` (for `n F ≠ 0`).
* EC-18.3 `sand_tendsto_bulk`: `c(t, x) → c*` as `x → ∞` at every `t > 0` (bulk far away).
* EC-18.4 `sand_tendsto_initial`: `c(t, x) → c*` as `t → 0⁺` at every `x ≥ 0` (initial
  condition, including at the electrode surface).
* EC-18.5 `sand_surface`: the surface concentration `c(t, 0) = c* − 2 i √t / (n F √(π D))`.
* EC-18.6 `sand_equation`: `c(τ, 0) = 0` if and only if `i √τ = n F c* √(π D) / 2`.
* EC-18.7 `sand_transition_time`: for `i > 0`, `n F > 0`, `c* > 0` the time
  `τ = π D (n F c*)² / (4 i²)` is positive, satisfies Sand's equation and `c(τ, 0) = 0`, the
  surface concentration is positive at every earlier time, and `τ` is the only time at which it
  vanishes.

**Setting and assumptions.** One space dimension; `D > 0` (and `t > 0` where the profile is
used) are explicit hypotheses; `n`, `F`, `i`, `c*` are arbitrary reals except in EC-18.7
(physically `n > 0`, `F` the Faraday constant, `i > 0` for a consuming reaction, `c* > 0`). The
profile takes the molar flux `j` as a parameter and the theorems apply it at `j = i/(n F)`. The
PDE is stated pointwise (`HasDerivAt` in `t`, `deriv (deriv ·)` in `x`) on the whole line, which
contains the physical domain `x > 0`; the error function is DD-06's
`erf z = (2/√π) ∫₀^z e^{−s²} ds`. Lean's conventions (`√t = 0` for `t < 0`, `x / 0 = 0`) make
EC-18.5–7 hold for every real time; only `t ≥ 0` is physical.

**Not covered.** Uniqueness of the solution of the initial–boundary-value problem (it needs a
growth or boundedness condition and is not proved here): the statement is that this explicit
profile *is a* solution with the right boundary, far-field and initial behaviour, and that its
surface value reaches zero exactly at Sand's `τ`. Also not covered: the behaviour after `τ`
(a second electrode reaction takes over and the formula no longer applies), migration and
convection, double-layer charging, non-planar electrodes, several electroactive species,
current-reversal and programmed-current chronopotentiometry, and the potential–time curve
(Karaoglanoff equation).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Electrochemistry/SandEquation.lean` under the same names.

Catalogue id: EC-18.
-/

namespace Coelestis.Electrochemistry

set_option autoImplicit false

open Real Set Filter Topology Coelestis.DefectsDiffusion

/-- The Sand concentration profile under a constant molar flux `j` into the electrode,
`c(t, x) = c* − 2 j √(t/(π D)) · exp(−x²/(4 D t)) + (j x / D) · erfc(x / (2√(D t)))`, with
`erfc = 1 − erf` and DD-06's error function. The electrochemical case is `j = i/(n F)`. -/
noncomputable def sandProfile (cStar j D t x : ℝ) : ℝ :=
  cStar - 2 * j * Real.sqrt (t / (π * D)) * Real.exp (-x ^ 2 / (4 * D * t)) +
    j * x / D * (1 - erf (x / (2 * Real.sqrt (D * t))))

/-- Sand's transition time `τ = π D (n F c*)² / (4 i²)`. -/
noncomputable def sandTransitionTime (n F i cStar D : ℝ) : ℝ :=
  π * D * (n * F * cStar) ^ 2 / (4 * i ^ 2)

/-- EC-18.1 (Fick's second law). For `D > 0`, `t > 0` the Sand profile is `C²` in `x` and
`∂c/∂t = D ∂²c/∂x²` at every `x`. -/
theorem sand_diffusion_equation {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (sandProfile cStar j D t) ∧
      HasDerivAt (fun s => sandProfile cStar j D s x)
        (D * deriv (deriv (sandProfile cStar j D t)) x) t := by
  sorry

/-- EC-18.2 (constant-current boundary condition). `D ∂c/∂x(t, 0) = i/(n F)`, and the current
density carried by the species, `−n F J(t, 0)` with `J = −D ∂c/∂x` CE-06/DD-07's Fick flux
`intrinsicFlux`, equals the applied `i`. -/
theorem sand_flux_boundary {n F i cStar D t : ℝ} (hD : 0 < D) (ht : 0 < t) (hnF : n * F ≠ 0) :
    D * deriv (sandProfile cStar (i / (n * F)) D t) 0 = i / (n * F) ∧
      -(n * F) * intrinsicFlux (fun _ => D) (sandProfile cStar (i / (n * F)) D t) 0 = i := by
  sorry

/-- EC-18.3 (bulk). Far from the electrode the concentration tends to the bulk value:
`c(t, x) → c*` as `x → ∞`, for `D > 0`, `t > 0`. -/
theorem sand_tendsto_bulk {cStar j D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (sandProfile cStar j D t) atTop (𝓝 cStar) := by
  sorry

/-- EC-18.4 (initial condition). At every point `x ≥ 0` the concentration tends to the bulk
value as `t → 0⁺`. -/
theorem sand_tendsto_initial {cStar j D x : ℝ} (hD : 0 < D) (hx : 0 ≤ x) :
    Tendsto (fun t => sandProfile cStar j D t x) (𝓝[>] 0) (𝓝 cStar) := by
  sorry

/-- EC-18.5 (surface concentration). `c(t, 0) = c* − 2 i √t / (n F √(π D))`. -/
theorem sand_surface (n F : ℝ) {i cStar D : ℝ} (hD : 0 ≤ D) (t : ℝ) :
    sandProfile cStar (i / (n * F)) D t 0 =
      cStar - 2 * i * Real.sqrt t / (n * F * Real.sqrt (π * D)) := by
  sorry

/-- EC-18.6 (Sand equation). The surface concentration vanishes at time `τ` exactly when
`i √τ = n F c* √(π D) / 2`. -/
theorem sand_equation {n F i cStar D : ℝ} (hD : 0 < D) (hnF : n * F ≠ 0) (τ : ℝ) :
    sandProfile cStar (i / (n * F)) D τ 0 = 0 ↔
      i * Real.sqrt τ = n * F * cStar * Real.sqrt (π * D) / 2 := by
  sorry

/-- EC-18.7 (transition time). For `i > 0`, `n F > 0`, `c* > 0` the time
`τ = π D (n F c*)² / (4 i²)` is positive and satisfies Sand's equation; the surface
concentration is zero at `τ`, positive at every earlier time, and zero at no other time. -/
theorem sand_transition_time {n F i cStar D : ℝ} (hD : 0 < D) (hnF : 0 < n * F) (hi : 0 < i)
    (hc : 0 < cStar) :
    0 < sandTransitionTime n F i cStar D ∧
      i * Real.sqrt (sandTransitionTime n F i cStar D) = n * F * cStar * Real.sqrt (π * D) / 2 ∧
      sandProfile cStar (i / (n * F)) D (sandTransitionTime n F i cStar D) 0 = 0 ∧
      (∀ t, t < sandTransitionTime n F i cStar D → 0 < sandProfile cStar (i / (n * F)) D t 0) ∧
      (∀ t, sandProfile cStar (i / (n * F)) D t 0 = 0 → t = sandTransitionTime n F i cStar D) := by
  sorry

end Coelestis.Electrochemistry
