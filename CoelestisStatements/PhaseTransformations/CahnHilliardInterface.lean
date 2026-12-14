import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# PT-11 · Cahn–Hilliard interface: tanh profile and interfacial tension (statement)

**Theory.** (Cahn and Hilliard 1958, "Free energy of a nonuniform system. I. Interfacial free
energy".) In the square-gradient theory the free energy of a flat interface between two coexisting
phases, per unit area, is `σ = ∫ (Δf(c) + κ (dc/dx)²) dx`, where `c(x)` is the composition profile
across the interface, `κ > 0` is the gradient-energy coefficient and `Δf(c)` is the free-energy
density measured from the common tangent (so `Δf ≥ 0`, vanishing at the two coexisting
compositions). The equilibrium profile is a stationary point of this functional, i.e. it solves the
Euler–Lagrange equation `2κ c'' = Δf'(c)`, and then `σ = 2 ∫ √(κ Δf(c)) dc` between the two phase
compositions.

This file states the result for the standard double well `Δf(c) = W (c² − 1)²`, `W > 0`, whose
phases sit at `c = ±1`:
* `c(x) = tanh(x/ξ)` with interface width `ξ = √(κ/W)` solves `2κ c'' = Δf'(c)`; among all
  `tanh(x/ξ)` with `ξ > 0` this width is the only one that does;
* the profile runs from `c = −1` at `x → −∞` to `c = +1` at `x → +∞`, and along it
  `κ c'² = Δf(c)` (equipartition of the two energy terms);
* the integrand `Δf(c) + κ c'²` is integrable on the whole line, and
  `σ = 2 ∫₋₁¹ √(κ Δf(c)) dc = (8/3) √(κ W)`, with `∫₋₁¹ √(κ Δf) dc = (4/3) √(κ W)`.

**Note on the width.** For `Δf = W(c² − 1)²` and `2κ c'' = Δf'(c)` the width is `ξ = √(κ/W)`;
`√(2κ/W)` belongs to other normalisations (e.g. `Δf = (W/2)(c² − 1)²`, or a gradient term `κ/2`).
`tanhProfile_isCahnHilliardInterface_iff` shows the width is forced.

**Setting.** Real numbers, one space dimension `x` normal to a flat interface. `deriv` is Mathlib's
derivative; `∫ x, …` is the Bochner integral over `ℝ` (integrability is stated separately, so the
value is not a junk default) and `∫ c in (-1)..1, …` the interval integral. `κ > 0` and `W > 0` are
explicit hypotheses. The Euler–Lagrange equation is taken as the definition of a stationary
profile (`IsCahnHilliardInterface`), with `Δf'` written as `deriv (doubleWell W)`.

**Not covered here.** The derivation of the Euler–Lagrange equation from the variation of the
functional, and that the tanh profile minimises `σ` among all profiles joining the two phases;
a general double well `Δf` (the change of variables `x ↦ c` that turns `σ` into
`2 ∫ √(κΔf) dc` for an arbitrary `Δf`); the link between `Δf` and the bulk free energy (common
tangent, PT-02) and the dependence of `W`, `κ` on temperature (critical scaling near `T_c`);
curved interfaces, three dimensions, and the Cahn–Hilliard dynamics (PT-12).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/PhaseTransformations/CahnHilliardInterface.lean` under the same names.
-/

namespace Coelestis.PhaseTransformations

open Real Filter Topology MeasureTheory Set

/-- Double-well excess free-energy density `Δf(c) = W (c² − 1)²`, measured from the common tangent,
with the two coexisting phases at `c = ±1`. -/
def doubleWell (W c : ℝ) : ℝ := W * (c ^ 2 - 1) ^ 2

/-- The interface profile `c(x) = tanh(x/ξ)` of width `ξ`. -/
noncomputable def tanhProfile (ξ x : ℝ) : ℝ := tanh (x / ξ)

/-- Interface width `ξ = √(κ/W)`. -/
noncomputable def interfaceWidth (κ W : ℝ) : ℝ := √(κ / W)

/-- `c` is a stationary (Euler–Lagrange) profile of the Cahn–Hilliard functional
`∫ (Δf(c) + κ c'²) dx` for the double well: `2κ c''(x) = Δf'(c(x))` for every `x`. -/
def IsCahnHilliardInterface (κ W : ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ x, 2 * κ * deriv (deriv c) x = deriv (doubleWell W) (c x)

/-- Interfacial tension of a profile `c` in the square-gradient (Cahn–Hilliard) theory:
`σ = ∫ (Δf(c(x)) + κ c'(x)²) dx` over the whole line. -/
noncomputable def squareGradientTension (κ W : ℝ) (c : ℝ → ℝ) : ℝ :=
  ∫ x, (doubleWell W (c x) + κ * deriv c x ^ 2)

/-- PT-11.1: `c(x) = tanh(x/ξ)` with `ξ = √(κ/W)` solves `2κ c'' = Δf'(c)`. -/
theorem tanhProfile_isCahnHilliardInterface {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    IsCahnHilliardInterface κ W (tanhProfile (interfaceWidth κ W)) := by
  sorry

/-- PT-11.2: among profiles `tanh(x/ξ)` with `ξ > 0`, the Euler–Lagrange equation holds exactly for
the width `ξ = √(κ/W)`. -/
theorem tanhProfile_isCahnHilliardInterface_iff {κ W ξ : ℝ} (hκ : 0 < κ) (hW : 0 < W)
    (hξ : 0 < ξ) :
    IsCahnHilliardInterface κ W (tanhProfile ξ) ↔ ξ = interfaceWidth κ W := by
  sorry

/-- PT-11.3: the two coexisting phases `c = ±1` are the zeros of the double well. -/
theorem doubleWell_one (W : ℝ) : doubleWell W 1 = 0 ∧ doubleWell W (-1) = 0 := by
  sorry

/-- PT-11.4: `Δf ≥ 0` for `W ≥ 0`. -/
theorem doubleWell_nonneg {W : ℝ} (hW : 0 ≤ W) (c : ℝ) : 0 ≤ doubleWell W c := by
  sorry

/-- PT-11.5: the profile connects the two phases: `c → 1` as `x → +∞`. -/
theorem tendsto_tanhProfile_atTop {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (tanhProfile ξ) atTop (𝓝 1) := by
  sorry

/-- PT-11.6: `c → −1` as `x → −∞`. -/
theorem tendsto_tanhProfile_atBot {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (tanhProfile ξ) atBot (𝓝 (-1)) := by
  sorry

/-- PT-11.7: equipartition `κ c'(x)² = Δf(c(x))` along the profile. -/
theorem tanhProfile_equipartition {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) (x : ℝ) :
    κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2 =
      doubleWell W (tanhProfile (interfaceWidth κ W) x) := by
  sorry

/-- PT-11.8: the tension integrand is integrable on the whole line (the integral is not a junk
value). -/
theorem integrable_tanhProfile_tension {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    Integrable fun x => doubleWell W (tanhProfile (interfaceWidth κ W) x) +
        κ * deriv (tanhProfile (interfaceWidth κ W)) x ^ 2 := by
  sorry

/-- PT-11.9: `∫₋₁¹ √(κΔf(c)) dc = (4/3)√(κW)`. -/
theorem integral_sqrt_doubleWell {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    ∫ c in (-1 : ℝ)..1, √(κ * doubleWell W c) = 4 / 3 * √(κ * W) := by
  sorry

/-- PT-11.10: the interfacial tension of the tanh profile is `σ = (8/3)√(κW)`. -/
theorem squareGradientTension_tanhProfile {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    squareGradientTension κ W (tanhProfile (interfaceWidth κ W)) = 8 / 3 * √(κ * W) := by
  sorry

/-- PT-11.11 (Cahn–Hilliard 1958): the interfacial tension equals `2 ∫₋₁¹ √(κ Δf(c)) dc`. -/
theorem squareGradientTension_eq_two_integral_sqrt {κ W : ℝ} (hκ : 0 < κ) (hW : 0 < W) :
    squareGradientTension κ W (tanhProfile (interfaceWidth κ W)) =
      2 * ∫ c in (-1 : ℝ)..1, √(κ * doubleWell W c) := by
  sorry

end Coelestis.PhaseTransformations
