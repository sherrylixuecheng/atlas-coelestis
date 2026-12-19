import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# AC-16 · Bondi accretion, isothermal case (γ = 1)

**Theory.** Steady, spherically symmetric, inviscid accretion of a gas onto a point mass
`M` in Newtonian gravity, with the gas at rest at infinity (density `ρ∞`, sound speed `c`).
The physical (transonic, critical) solution passes through a sonic point and fixes the
accretion rate `Ṁ = 4π λ G² M² ρ∞ / c³` (Bondi 1952).

**Version formalized: isothermal flow only (polytropic index γ = 1).** Pressure is
`p = c² ρ` with constant isothermal sound speed `c > 0`, so `λ = λ(1) = e^{3/2}/4`
(`isothermalBondiLambda`). The general polytropic case `1 < γ < 5/3`, with
`λ(γ) = (1/2)^{(γ+1)/(2(γ-1))} ((5 − 3γ)/4)^{−(5−3γ)/(2(γ−1))}`, is **not** covered here.

**Model (explicit hypotheses).** On `r > 0` the density `ρ r` and the inflow speed
`v r` (radial velocity `−v`, so `v > 0` for inflow) satisfy

* steady continuity, `4π r² ρ(r) v(r) = Ṁ` (constant mass inflow rate), and
* the isothermal Bernoulli integral with the state at infinity,
  `v²/2 + c² ln ρ − GM/r = c² ln ρ∞`; the constant is the value of the left-hand side
  for `v → 0`, `ρ → ρ∞`, `GM/r → 0`, and enters as a stated hypothesis (the limits at
  infinity are not themselves formalized).

**Results.**
* AC-16.1 `bondi_isothermal_wind_equation`: if `ρ > 0` and `ρ`, `v` are differentiable at
  `r > 0`, differentiating the two integrals gives the wind equation in cleared form
  `r² (v² − c²) v' = v (2c² r − GM)`, i.e. `(v − c²/v) v' = 2c²/r − GM/r²` for `v ≠ 0`.
* AC-16.2 `sonic_numerator_eq_zero_iff`: the right-hand factor `2c² r − GM` vanishes
  iff `r = r_s = GM/(2c²)` (`sonicRadius`).
* AC-16.3 `transonic_point_eq_sonicRadius`: a smooth solution that reaches the sound
  speed, `v(r₀) = c`, does so exactly at `r₀ = r_s`.
* AC-16.4 `sonic_point_speed`: conversely, at `r_s` a solution with `v'(r_s) ≠ 0` and
  `v(r_s) > 0` has `v(r_s) = c` (regularity forces the sonic condition).
* AC-16.5 `bondi_isothermal_sonic_density`: Bernoulli at `r_s` with `v(r_s) = c` gives
  `ρ(r_s) = ρ∞ e^{3/2}`.
* AC-16.6 `bondi_isothermal_accretion_rate`: then continuity at `r_s` gives
  `Ṁ = 4π λ G² M² ρ∞ / c³` with `λ = e^{3/2}/4`.
* AC-16.7 `bondi_isothermal_transonic`: combining 16.3, 16.5 and 16.6 for a transonic
  solution.

**Proof sketch.** Both integrals are constant on the neighbourhood `(0, ∞)` of `r`, so
their derivatives vanish: `2ρv + rρ'v + rρv' = 0` and `vv' + c² ρ'/ρ + GM/r² = 0`.
Eliminating `ρ'/ρ` gives the wind equation. At `r_s`, `GM/r_s = 2c²`, so Bernoulli reads
`c²/2 + c² ln ρ_s − 2c² = c² ln ρ∞`, i.e. `ln ρ_s = ln ρ∞ + 3/2`; continuity then gives
`Ṁ = 4π (GM/(2c²))² ρ∞ e^{3/2} c = π e^{3/2} G² M² ρ∞ / c³`.

**Not covered.** General polytropic index `γ ≠ 1` (see above); existence and uniqueness of
the global transonic solution (the implicit Lambert-W solution) and the classification of
the other solution branches; the limits at infinity behind the Bernoulli constant;
Bondi–Hoyle–Lyttleton accretion with relative motion; radiation feedback; relativistic
(Michel) accretion.

Units: SI; `G` in m³ kg⁻¹ s⁻², `M` in kg, `c` and `v` in m/s, `ρ` in kg/m³, `r` in m,
`Ṁ` in kg/s. Logarithms of densities are taken in a fixed unit, which cancels.
-/

namespace Coelestis.Astrophysics

/-- Isothermal sonic radius `r_s = GM/(2c²)`. -/
noncomputable def sonicRadius (G M c : ℝ) : ℝ :=
  G * M / (2 * c ^ 2)

/-- Isothermal Bondi eigenvalue `λ(γ = 1) = e^{3/2}/4`. -/
noncomputable def isothermalBondiLambda : ℝ :=
  Real.exp (3 / 2) / 4

/-- AC-16.1: the isothermal wind equation, in cleared form
`r² (v² − c²) v' = v (2c² r − GM)`, obtained by differentiating steady continuity and the
isothermal Bernoulli integral at a point `r > 0` where `ρ > 0` and `ρ`, `v` are
differentiable. -/
theorem bondi_isothermal_wind_equation {G M c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hCont : ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r : ℝ, 0 < r →
      v r ^ 2 / 2 + c ^ 2 * Real.log (ρ r) - G * M / r = c ^ 2 * Real.log ρinf)
    {r ρ' v' : ℝ} (hr : 0 < r) (hρpos : 0 < ρ r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r) :
    r ^ 2 * (v r ^ 2 - c ^ 2) * v' = v r * (2 * c ^ 2 * r - G * M) := by
  sorry

/-- AC-16.2: the right-hand factor `2c² r − GM` of the wind equation vanishes exactly at
the sonic radius `r_s = GM/(2c²)`. -/
theorem sonic_numerator_eq_zero_iff {G M c r : ℝ} (hc : c ≠ 0) :
    2 * c ^ 2 * r - G * M = 0 ↔ r = sonicRadius G M c := by
  sorry

/-- AC-16.3: a solution that is differentiable where it reaches the sound speed,
`v(r₀) = c`, reaches it exactly at the sonic radius. -/
theorem transonic_point_eq_sonicRadius {G M c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hCont : ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r : ℝ, 0 < r →
      v r ^ 2 / 2 + c ^ 2 * Real.log (ρ r) - G * M / r = c ^ 2 * Real.log ρinf)
    {r₀ ρ' v' : ℝ} (hr₀ : 0 < r₀) (hρpos : 0 < ρ r₀)
    (hρ : HasDerivAt ρ ρ' r₀) (hv : HasDerivAt v v' r₀)
    (hc : 0 < c) (hSonic : v r₀ = c) :
    r₀ = sonicRadius G M c := by
  sorry

/-- AC-16.4: regularity at the sonic radius. If the solution is differentiable at
`r_s` with `v'(r_s) ≠ 0` and `v(r_s) > 0`, then `v(r_s) = c`. -/
theorem sonic_point_speed {G M c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hCont : ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r : ℝ, 0 < r →
      v r ^ 2 / 2 + c ^ 2 * Real.log (ρ r) - G * M / r = c ^ 2 * Real.log ρinf)
    {r ρ' v' : ℝ} (hr : 0 < r) (hrs : r = sonicRadius G M c) (hρpos : 0 < ρ r)
    (hρ : HasDerivAt ρ ρ' r) (hv : HasDerivAt v v' r)
    (hc : 0 < c) (hvpos : 0 < v r) (hv' : v' ≠ 0) :
    v r = c := by
  sorry

/-- AC-16.5: Bernoulli at the sonic radius with `v(r_s) = c` gives
`ρ(r_s) = ρ∞ e^{3/2}`. -/
theorem bondi_isothermal_sonic_density {G M c ρinf : ℝ} {ρ v : ℝ → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hρinf : 0 < ρinf)
    (hρs : 0 < ρ (sonicRadius G M c)) (hvs : v (sonicRadius G M c) = c)
    (hBernS : v (sonicRadius G M c) ^ 2 / 2 + c ^ 2 * Real.log (ρ (sonicRadius G M c)) -
      G * M / sonicRadius G M c = c ^ 2 * Real.log ρinf) :
    ρ (sonicRadius G M c) = ρinf * Real.exp (3 / 2) := by
  sorry

/-- AC-16.6: the isothermal Bondi accretion rate `Ṁ = 4π λ G² M² ρ∞ / c³`,
`λ = e^{3/2}/4`, from continuity and Bernoulli at the sonic radius with `v(r_s) = c`. -/
theorem bondi_isothermal_accretion_rate {G M c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hρinf : 0 < ρinf)
    (hρs : 0 < ρ (sonicRadius G M c)) (hvs : v (sonicRadius G M c) = c)
    (hBernS : v (sonicRadius G M c) ^ 2 / 2 + c ^ 2 * Real.log (ρ (sonicRadius G M c)) -
      G * M / sonicRadius G M c = c ^ 2 * Real.log ρinf)
    (hContS : 4 * Real.pi * sonicRadius G M c ^ 2 * ρ (sonicRadius G M c) *
      v (sonicRadius G M c) = Mdot) :
    Mdot = 4 * Real.pi * isothermalBondiLambda * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  sorry

/-- AC-16.7: for a transonic solution, reaching the sound speed at `r₀` (where `ρ` and
`v` are differentiable) forces `r₀ = r_s`, `ρ(r_s) = ρ∞ e^{3/2}` and
`Ṁ = 4π λ G² M² ρ∞ / c³` with `λ = e^{3/2}/4`. -/
theorem bondi_isothermal_transonic {G M c ρinf Mdot : ℝ} {ρ v : ℝ → ℝ}
    (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hρinf : 0 < ρinf)
    (hCont : ∀ r : ℝ, 0 < r → 4 * Real.pi * r ^ 2 * ρ r * v r = Mdot)
    (hBern : ∀ r : ℝ, 0 < r →
      v r ^ 2 / 2 + c ^ 2 * Real.log (ρ r) - G * M / r = c ^ 2 * Real.log ρinf)
    {r₀ ρ' v' : ℝ} (hr₀ : 0 < r₀) (hρpos : 0 < ρ r₀)
    (hρ : HasDerivAt ρ ρ' r₀) (hv : HasDerivAt v v' r₀) (hSonic : v r₀ = c) :
    r₀ = sonicRadius G M c ∧ ρ r₀ = ρinf * Real.exp (3 / 2) ∧
      Mdot = 4 * Real.pi * isothermalBondiLambda * G ^ 2 * M ^ 2 * ρinf / c ^ 3 := by
  sorry

end Coelestis.Astrophysics
