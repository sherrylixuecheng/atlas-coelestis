import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CoelestisStatements.Astrophysics.VirialStar

set_option autoImplicit false

/-!
# Lane–Emden equation derived from hydrostatic equilibrium and a polytrope (AC-01 extension)

The converse direction of AC-13.5. AC-13.5 builds a hydrostatic star from a Lane–Emden solution;
here a hydrostatic star (AC-13 `IsHydrostaticStar`) with a polytropic equation of state yields a
Lane–Emden solution.

Setting and assumptions, collected in `IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ`:
* `IsHydrostaticStar G R ρ P m` (AC-13): mass continuity, hydrostatic equilibrium on `0 < r < R`,
  `m(0) = 0`, `P(R) = 0`, and continuity of `ρ`, `P`, `m` on `[0, R]`;
* real polytropic index `n > 0`, polytropic constant `K > 0`, central density `ρ_c > 0`,
  gravitational constant `G > 0`, length scale `α > 0` with
  `α² = (n + 1) K ρ_c^(1/n − 1) / (4π G)`;
* the radius is `R = α ξ₁`;
* polytropic equation of state `P = K ρ^(1 + 1/n)` on `0 < r < R` (real power);
* `ρ(α ξ) = ρ_c θ(ξ)^n` for `0 ≤ ξ < ξ₁` (real power), and `ρ(0) = ρ_c`;
* `θ > 0` on `0 < ξ < ξ₁`.

Results:
* `IsPolytropicHydrostaticStar.mass_eq`: `m(α ξ) = −4π α³ ρ_c ξ² θ'(ξ)` on `0 < ξ < ξ₁`
  (the mass function of AC-13.5, now derived).
* `IsPolytropicHydrostaticStar.laneEmden`: on `0 < ξ < ξ₁`, `θ` is differentiable and `θ'` has
  derivative `−(2/ξ) θ' − θ^n`; `IsPolytropicHydrostaticStar.laneEmden_ode` gives the equation
  `θ'' + (2/ξ) θ' + θ^n = 0`. No differentiability of `θ` is assumed: it follows from that of `P`.
* `IsPolytropicHydrostaticStar.centre_value`: `θ(0) = 1`, under the extra explicit hypothesis
  `0 ≤ θ(0)`. Without it the real power allows `θ(0)^n = 1` with `θ(0) < 0` (for example
  `n = 2`, `θ(0) = −1`), because the profile relations only fix `θ(0)^n`.
* `IsPolytropicHydrostaticStar.centre_slope`: `θ'(0) = 0` as a right derivative on `[0, ∞)`,
  under the same hypothesis `0 ≤ θ(0)`. Regularity of the centre comes from AC-13: continuity
  of `ρ` at `0` and `m(0) = 0` give `|m(r)| ≤ 4π B r³`, so `|θ'(ξ)| ≤ (B/ρ_c) ξ → 0`.

Proof sketch: on `0 < ξ < ξ₁`, `P(α ξ) = K ρ_c^(1+1/n) θ^(n+1)`, so `θ = (P(α ξ)/(K ρ_c^(1+1/n)))^(1/(n+1))`
is differentiable; comparing the two derivatives of `P(α ξ)` and cancelling `θ^n > 0` gives the
mass relation; differentiating it with mass continuity gives `(ξ² θ')' = −ξ² θ^n`. At the centre
the mean value theorem bounds `m`, and `hasDerivWithinAt_Ici_of_tendsto_deriv` gives the slope.

Not covered: AC-01's `IsLaneEmdenSolution` is not concluded. That predicate needs a natural index,
the equation on all `ξ > 0` (a star only determines `θ` on `[0, ξ₁)`), and a two-sided
derivative at `0` (a star does not determine `θ` for `ξ < 0`). The surface condition
`θ(ξ₁) = 0`, the Poisson-equation route, `n = 0` (incompressible) and `n = ∞` (isothermal) are
not treated.

Catalogue id: AC-38 (extension of AC-13). Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.Astrophysics

open Real Set Filter Topology

/-- A hydrostatic star (AC-13) with polytropic equation of state `P = K ρ^(1+1/n)`, density
`ρ(α ξ) = ρ_c θ(ξ)^n` on `[0, ξ₁)`, `θ > 0` on `(0, ξ₁)`, radius `R = α ξ₁` and Lane–Emden
length scale `α² = (n + 1) K ρ_c^(1/n − 1) / (4π G)`. -/
structure IsPolytropicHydrostaticStar (G R : ℝ) (ρ P m : ℝ → ℝ) (n K ρc α ξ₁ : ℝ)
    (θ : ℝ → ℝ) : Prop where
  hydrostatic : IsHydrostaticStar G R ρ P m
  index_pos : 0 < n
  constant_pos : 0 < K
  centralDensity_pos : 0 < ρc
  gravity_pos : 0 < G
  scale_pos : 0 < α
  scale_sq : α ^ 2 = (n + 1) * K * ρc ^ (1 / n - 1) / (4 * π * G)
  radius : α * ξ₁ = R
  polytrope : ∀ r ∈ Ioo 0 R, P r = K * ρ r ^ (1 + 1 / n)
  density : ∀ ξ ∈ Ico 0 ξ₁, ρ (α * ξ) = ρc * θ ξ ^ n
  centre_density : ρ 0 = ρc
  theta_pos : ∀ ξ ∈ Ioo 0 ξ₁, 0 < θ ξ

namespace IsPolytropicHydrostaticStar

variable {G R : ℝ} {ρ P m : ℝ → ℝ} {n K ρc α ξ₁ : ℝ} {θ : ℝ → ℝ}

/-- `θ` is differentiable on `0 < ξ < ξ₁`, since `θ = (P(α ξ)/(K ρ_c^(1+1/n)))^(1/(n+1))`
there and `P` is differentiable by hydrostatic equilibrium. -/
theorem differentiableAt (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) : DifferentiableAt ℝ θ ξ := by
  sorry

/-- The mass function of AC-13.5, derived: `m(α ξ) = −4π α³ ρ_c ξ² θ'(ξ)` on `0 < ξ < ξ₁`. -/
theorem mass_eq (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    m (α * ξ) = -(4 * π * α ^ 3 * ρc * (ξ ^ 2 * deriv θ ξ)) := by
  sorry

/-- Lane–Emden equation on `0 < ξ < ξ₁`: `θ` is differentiable and `θ'` has derivative
`−(2/ξ) θ' − θ^n` (real power `θ^n`). -/
theorem laneEmden (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    DifferentiableAt ℝ θ ξ ∧
      HasDerivAt (deriv θ) (-(2 / ξ * deriv θ ξ) - θ ξ ^ n) ξ := by
  sorry

/-- Lane–Emden equation in the form `θ'' + (2/ξ) θ' + θ^n = 0` on `0 < ξ < ξ₁`. -/
theorem laneEmden_ode (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    {ξ : ℝ} (hξ : ξ ∈ Ioo 0 ξ₁) :
    deriv (deriv θ) ξ + 2 / ξ * deriv θ ξ + θ ξ ^ n = 0 := by
  sorry

/-- Centre value `θ(0) = 1`, given `0 ≤ θ(0)` (the profile relations only fix `θ(0)^n = 1`). -/
theorem centre_value (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    (hCentre : 0 ≤ θ 0) : θ 0 = 1 := by
  sorry

/-- Centre slope `θ'(0) = 0`, as a right derivative on `[0, ∞)`, given `0 ≤ θ(0)`. -/
theorem centre_slope (hPoly : IsPolytropicHydrostaticStar G R ρ P m n K ρc α ξ₁ θ)
    (hCentre : 0 ≤ θ 0) : HasDerivWithinAt θ 0 (Ici 0) 0 := by
  sorry

end IsPolytropicHydrostaticStar

end Coelestis.Astrophysics
