import Mathlib

/-!
# Warburg impedance of semi-infinite linear diffusion

**Theory.** A small sinusoidal surface flux `Re(j̃ e^{iωt})` of an electroactive species into a
solution occupying `x ≥ 0` drives, by Fick's second law `∂c/∂t = D ∂²c/∂x²`, a concentration
perturbation `Re(c̃(x) e^{iωt})` whose phasor solves the frequency-domain boundary problem

  `i ω c̃ = D c̃″` on `x ≥ 0`,  `−D c̃′(0) = j̃`,  `c̃` bounded.

With `k = (1 + i) √(ω/(2D))` (so `k² = iω/D`, `Re k > 0`) the unique bounded solution is
`c̃(x) = j̃/(D k) · e^{−k x}`, and the concentration impedance is

  `c̃(0)/j̃ = 1/(D k) = (1 − i)/√(2 D ω)`,

phase `−45°` and modulus `∝ ω^{−1/2}` (Warburg 1899). Multiplying by a linearised
concentration-to-potential factor `β` gives the Warburg form `Z(ω) = σ ω^{−1/2} (1 − i)` with
`σ = β/√(2D)`.

**Results.**
* `warburgK_sq`: `D k² = i ω`; `warburgK_re_pos`: `Re k > 0`.
* `warburg_profile_diffusion`: the profile satisfies `i ω c̃(x) = D c̃″(x)` at every `x`.
* `warburg_profile_flux`: the surface flux condition `−D c̃′(0) = j̃`.
* `warburg_profile_bounded`: `‖c̃(x)‖ ≤ ‖j̃/(D k)‖` for `x ≥ 0`.
* `warburg_unique`: every `C²` solution on `x ≥ 0` (derivatives given as `HasDerivAt` at each
  `x ≥ 0`) of the diffusion equation and flux condition that is bounded on `x ≥ 0` equals the
  profile there.
* `warburg_impedance`: `1/(D k) = (1 − i)/√(2 D ω)`.
* `warburg_sigma_form`: for `j̃ ≠ 0` and any real factor `β`,
  `β c̃(0)/j̃ = (β/√(2D)/√ω) (1 − i)`.

**Setting and assumptions.** One space dimension, `D > 0` and `ω > 0` explicit hypotheses,
complex phasors `ℂ`, small-signal (linear) regime so that the phasor equation is the stated
linear ODE. The uniqueness class asks for two-sided derivatives at every `x ≥ 0` (including the
surface point) and boundedness on `x ≥ 0`. The factor `β` converting the surface concentration
phasor into a potential phasor is a hypothesis-level input: its Nernstian value
(`RT/(n²F² c*)`-type coefficients) is not stated or derived here.

Version: semi-infinite planar diffusion of one species, flux boundary condition.

**Not covered.** Finite-length Warburg elements (transmissive and reflective), the full Randles
circuit, both-species Warburg coefficients, the derivation of `β` from the Nernst equation, and
the time-domain justification of the phasor reduction. EC-29's high-frequency de Levie limit
has the same `(1 − i)ω^{−1/2}` shape but is a different model (porous electrode); no graph edge
is asserted here.

Proof sketch: `k² = (1+i)² ω/(2D) = iω/D`. The profile is a constant times `e^{−kx}`, so
`c̃′ = −k c̃` and `c̃″ = k² c̃`. For uniqueness, `A(x) = (k c − c′)/(2k) · e^{kx}` and
`B(x) = (k c + c′)/(2k) · e^{−kx}` have zero derivative on `x ≥ 0`, so
`c(x) = A(0) e^{−kx} + B(0) e^{kx}`; boundedness and `Re k > 0` force `B(0) = 0`, and the flux
condition fixes `A(0) = j̃/(D k)`.

Sources (pending verification): Warburg, Ann. Phys. 303, 493–499 (1899).
Catalogue id: EC-31 (related to EC-15, gap audit F row 16). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Complex

/-- Complex decay constant `k = (1 + i) √(ω/(2D))` of the diffusion wave. -/
noncomputable def warburgK (D ω : ℝ) : ℂ :=
  (1 + I) * (Real.sqrt (ω / (2 * D)) : ℂ)

/-- Concentration phasor `c̃(x) = j̃/(D k) · e^{−k x}` for surface flux phasor `j̃`. -/
noncomputable def warburgProfile (D ω : ℝ) (j : ℂ) (x : ℝ) : ℂ :=
  j / ((D : ℂ) * warburgK D ω) * cexp (-warburgK D ω * x)

/-- **Dispersion relation.** `D k² = i ω`, i.e. `k² = iω/D`. -/
theorem warburgK_sq {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    (D : ℂ) * warburgK D ω ^ 2 = I * ω := by
  sorry

/-- **Decay.** `Re k = √(ω/(2D)) > 0`. -/
theorem warburgK_re_pos {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) : 0 < (warburgK D ω).re := by
  sorry

/-- **The profile solves the phasor diffusion equation** `i ω c̃ = D c̃″` at every `x`. -/
theorem warburg_profile_diffusion {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) (x : ℝ) :
    I * ω * warburgProfile D ω j x = D * deriv (deriv (warburgProfile D ω j)) x := by
  sorry

/-- **Surface flux condition** `−D c̃′(0) = j̃`. -/
theorem warburg_profile_flux {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) :
    -(D : ℂ) * deriv (warburgProfile D ω j) 0 = j := by
  sorry

/-- **Boundedness.** On `x ≥ 0` the profile is bounded by its surface value. -/
theorem warburg_profile_bounded {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) :
    ∀ x : ℝ, 0 ≤ x → ‖warburgProfile D ω j x‖ ≤ ‖j / ((D : ℂ) * warburgK D ω)‖ := by
  sorry

/-- **Uniqueness.** A solution of the phasor diffusion equation on `x ≥ 0` with the surface flux
condition that stays bounded on `x ≥ 0` is the Warburg profile there. -/
theorem warburg_unique {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (j : ℂ) (c c1 c2 : ℝ → ℂ)
    (hc : ∀ x : ℝ, 0 ≤ x → HasDerivAt c (c1 x) x)
    (hc1 : ∀ x : ℝ, 0 ≤ x → HasDerivAt c1 (c2 x) x)
    (hDiff : ∀ x : ℝ, 0 ≤ x → (D : ℂ) * c2 x = I * ω * c x)
    (hFlux : -(D : ℂ) * c1 0 = j)
    (hBdd : ∃ M : ℝ, ∀ x : ℝ, 0 ≤ x → ‖c x‖ ≤ M) :
    ∀ x : ℝ, 0 ≤ x → c x = warburgProfile D ω j x := by
  sorry

/-- **Warburg impedance.** `c̃(0)/j̃ = 1/(D k) = (1 − i)/√(2 D ω)`. -/
theorem warburg_impedance {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) :
    1 / ((D : ℂ) * warburgK D ω) = (1 - I) / (Real.sqrt (2 * D * ω) : ℂ) := by
  sorry

/-- **Warburg coefficient form.** With a real concentration-to-potential factor `β` (taken as
given), `β c̃(0)/j̃ = σ ω^{−1/2} (1 − i)` with `σ = β/√(2D)`. -/
theorem warburg_sigma_form {D ω : ℝ} (hD : 0 < D) (hω : 0 < ω) (β : ℝ) {j : ℂ} (hj : j ≠ 0) :
    (β : ℂ) * (warburgProfile D ω j 0 / j) =
      ((β / Real.sqrt (2 * D) / Real.sqrt ω : ℝ) : ℂ) * (1 - I) := by
  sorry

end Coelestis.Electrochemistry
