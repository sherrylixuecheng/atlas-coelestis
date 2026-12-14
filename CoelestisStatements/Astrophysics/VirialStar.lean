import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CoelestisStatements.Astrophysics.LaneEmden

set_option autoImplicit false

/-!
# AC-13 · Newtonian hydrostatic equilibrium and the virial theorem for a star

A static, spherically symmetric, non-rotating star of radius `R` in Newtonian gravity is described
by its density `ρ(r)`, pressure `P(r)` and enclosed mass `m(r)` as functions of the radius `r`.
`IsHydrostaticStar G R ρ P m` records the equations of stellar structure used here:

* mass continuity `dm/dr = 4π r² ρ` on `0 < r < R`, with `m(0) = 0`;
* hydrostatic equilibrium `dP/dr = −G m ρ / r²` on `0 < r < R`;
* surface condition `P(R) = 0`;
* regular centre: `ρ`, `P` and `m` are continuous on the closed interval `[0, R]` (in particular
  finite at `r = 0`).

The **gravitational potential energy** is taken in its shell form
`Ω = −∫₀^R G m(r) dm / r = −∫₀^R G m(r) ρ(r) 4π r dr`. For an ideal
**monatomic** gas the internal (thermal kinetic) energy density is `(3/2) P`, so the thermal energy
is `K = (3/2) ∫₀^R P 4π r² dr`.

Results:
* AC-13.1: `m(r) = ∫₀^r 4π s² ρ(s) ds` for `0 ≤ r ≤ R`.
* AC-13.2 (virial identity): `3 ∫₀^R P 4π r² dr = −Ω`, from `d(r³P)/dr = 3r²P − G m ρ r` and
  `r³P = 0` at both ends.
* AC-13.3 (virial theorem): `2K + Ω = 0` for an ideal monatomic gas.
* AC-13.4: the uniform-density star `ρ = ρ₀`, `m = (4π/3) ρ₀ r³`, `P = (2π/3) G ρ₀² (R² − r²)` is
  a hydrostatic star and `Ω = −(3/5) G M² / R` with `M = m(R)`.
* AC-13.5 (Lane–Emden profiles, reusing AC-01 `IsLaneEmdenSolution`): a solution `θ` of index
  `n` with a zero at `ξ₁ > 0` gives profiles satisfying `IsHydrostaticStar`, with radius `a ξ₁`,
  `ρ = ρ_c θ(r/a)^n`, `P = P_c θ(r/a)^(n+1)` and `m = −4π a³ ρ_c (r/a)² θ'(r/a)`, whenever
  `(n + 1) P_c = 4π G a² ρ_c²`. Positivity, the first-zero condition and a polytropic
  equation of state are not proved; the index `n` may be zero.

Not covered: the equivalence of the shell form of `Ω` with the pair double integral
`−(G/2) ∬ ρ ρ' / |x − x'|` or with `∫ ρ Φ / 2`; the Poisson-equation route to hydrostatic
equilibrium; the converse of AC-13.5 (that every polytropic hydrostatic star comes from a
Lane–Emden solution, which needs `ρ > 0` inside the star and the real power `ρ^(1/n)`); equations of state
other than the ideal monatomic gas (`K = (3/2)∫P dV` is a hypothesis-free definition, its meaning
as kinetic energy is the modelling assumption); time-dependent, rotating, magnetized or
relativistic stars (AC-10); stars with an infinite radius. Positivity of `G`, `ρ` or `P` is not
assumed, since the identity does not need it. The particle virial theorem of classical mechanics
(MD-08, vendored lean-mechanics `ClassicalMechanics.ParticleSystem.virial`) is a different,
time-averaged statement and is not used.
-/

namespace Coelestis.Astrophysics

open Real Set intervalIntegral

/-- Newtonian hydrostatic star of radius `R` with density `ρ`, pressure `P` and enclosed mass `m`
(gravitational constant `G`): mass continuity, hydrostatic equilibrium, `m(0) = 0`, `P(R) = 0`,
and continuity of `ρ`, `P`, `m` on `[0, R]` (regular centre). -/
structure IsHydrostaticStar (G R : ℝ) (ρ P m : ℝ → ℝ) : Prop where
  radius_pos : 0 < R
  continuousOn_density : ContinuousOn ρ (Icc 0 R)
  continuousOn_pressure : ContinuousOn P (Icc 0 R)
  continuousOn_mass : ContinuousOn m (Icc 0 R)
  mass_centre : m 0 = 0
  mass_continuity : ∀ r ∈ Ioo 0 R, HasDerivAt m (4 * π * r ^ 2 * ρ r) r
  hydrostatic : ∀ r ∈ Ioo 0 R, HasDerivAt P (-(G * m r * ρ r / r ^ 2)) r
  pressure_surface : P R = 0

/-- Gravitational potential energy `Ω = −∫₀^R G m dm / r = −∫₀^R G m(r) ρ(r) 4π r dr`. -/
noncomputable def gravitationalEnergy (G R : ℝ) (ρ m : ℝ → ℝ) : ℝ :=
  -∫ r in (0)..R, G * m r * ρ r * (4 * π * r)

/-- Volume integral of the pressure, `∫₀^R P(r) 4π r² dr`. -/
noncomputable def pressureIntegral (R : ℝ) (P : ℝ → ℝ) : ℝ :=
  ∫ r in (0)..R, P r * (4 * π * r ^ 2)

/-- Thermal energy of an ideal monatomic gas, `K = (3/2) ∫ P dV`. -/
noncomputable def monatomicThermalEnergy (R : ℝ) (P : ℝ → ℝ) : ℝ :=
  3 / 2 * pressureIntegral R P

/-- AC-13.1: the enclosed mass is `m(r) = ∫₀^r 4π s² ρ(s) ds` for `0 ≤ r ≤ R`. -/
theorem IsHydrostaticStar.mass_eq_integral {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    m r = ∫ s in (0)..r, 4 * π * s ^ 2 * ρ s := by
  sorry

/-- AC-13.2 (virial identity): `3 ∫₀^R P 4π r² dr = −Ω`. -/
theorem IsHydrostaticStar.three_pressureIntegral {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) :
    3 * pressureIntegral R P = -gravitationalEnergy G R ρ m := by
  sorry

/-- AC-13.3 (virial theorem): for an ideal monatomic gas, `2K + Ω = 0`. -/
theorem IsHydrostaticStar.virial {G R : ℝ} {ρ P m : ℝ → ℝ}
    (hStar : IsHydrostaticStar G R ρ P m) :
    2 * monatomicThermalEnergy R P + gravitationalEnergy G R ρ m = 0 := by
  sorry

/-- Enclosed mass of the uniform-density star, `(4π/3) ρ₀ r³`. -/
noncomputable def uniformMass (ρ₀ r : ℝ) : ℝ := 4 * π / 3 * ρ₀ * r ^ 3

/-- Pressure of the uniform-density star of radius `R`, `(2π/3) G ρ₀² (R² − r²)`. -/
noncomputable def uniformPressure (G R ρ₀ r : ℝ) : ℝ := 2 * π / 3 * G * ρ₀ ^ 2 * (R ^ 2 - r ^ 2)

/-- AC-13.4: the uniform-density star is a hydrostatic star, and its gravitational energy is
`Ω = −(3/5) G M² / R` with total mass `M = (4π/3) ρ₀ R³`. -/
theorem uniformStar {G R ρ₀ : ℝ} (hR : 0 < R) :
    IsHydrostaticStar G R (fun _ => ρ₀) (uniformPressure G R ρ₀) (uniformMass ρ₀) ∧
      gravitationalEnergy G R (fun _ => ρ₀) (uniformMass ρ₀) =
        -(3 / 5 * G * uniformMass ρ₀ R ^ 2 / R) := by
  sorry

/-- AC-13.5: a Lane–Emden solution with a zero at `ξ₁ > 0` gives profiles satisfying
the hydrostatic equations at radius `R = a ξ₁`, with `ρ = ρ_c θ(r/a)^n`, `P = P_c θ(r/a)^(n+1)`,
and `m = −4π a³ ρ_c (r/a)² θ'(r/a)`, provided `(n + 1) P_c = 4π G a² ρ_c²`. -/
theorem IsLaneEmdenSolution.isHydrostaticStar {n : ℕ} {θ : ℝ → ℝ}
    (hθ : IsLaneEmdenSolution n θ) {G a ρc Pc ξ₁ : ℝ} (ha : 0 < a) (hξ₁ : 0 < ξ₁)
    (hzero : θ ξ₁ = 0) (hscale : (n + 1) * Pc = 4 * π * G * a ^ 2 * ρc ^ 2) :
    IsHydrostaticStar G (a * ξ₁) (fun r => ρc * θ (r / a) ^ n)
      (fun r => Pc * θ (r / a) ^ (n + 1))
      (fun r => -(4 * π * a ^ 3 * ρc * ((r / a) ^ 2 * deriv θ (r / a)))) := by
  sorry

end Coelestis.Astrophysics
