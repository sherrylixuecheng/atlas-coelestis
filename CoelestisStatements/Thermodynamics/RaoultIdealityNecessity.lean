import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Raoult's law requires an ideal chemical potential (TH-08)

Theory: a component of a binary regular solution, with liquid chemical potential
`μ₀ + RT log x + Ω (1 - x)²`, is in equilibrium with an ideal vapour whose chemical potential
is `μ₀ + RT log (p / pStar)`; `pStar` is the vapour pressure of the pure liquid.
Assumptions: `RT > 0`, positive pressures, mole fraction `x > 0`.
Results: the equilibrium pressure is `x exp (Ω (1 - x)² / RT) pStar`; at `0 < x < 1` Raoult's
law `p = x pStar` holds exactly when `Ω = 0`; at `Ω = RT`, `x = 1/2` it fails.
Proof sketch: injectivity of the logarithm on positive reals, then cancellation.
Not covered: nonideal vapour, the Poynting correction, more than two components.
Catalogue id: TH-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

/-- Chemical potential of a component of a binary regular solution. -/
noncomputable def regularLiquidPotential (RT Ω μ₀ x : ℝ) : ℝ :=
  μ₀ + RT * Real.log x + Ω * (1 - x) ^ 2

/-- Ideal-vapour chemical potential, referred to the pure liquid at its vapour pressure. -/
noncomputable def idealVapourPotential (RT μ₀ pStar p : ℝ) : ℝ :=
  μ₀ + RT * Real.log (p / pStar)

/-- Equality of the chemical potentials fixes the partial pressure. -/
theorem regular_solution_pressure_iff {RT Ω μ₀ pStar p x : ℝ} (hRT : 0 < RT)
    (hStar : 0 < pStar) (hp : 0 < p) (hx : 0 < x) :
    regularLiquidPotential RT Ω μ₀ x = idealVapourPotential RT μ₀ pStar p ↔
      p = x * Real.exp (Ω / RT * (1 - x) ^ 2) * pStar := by
  sorry

/-- At an interior composition Raoult's law holds exactly for the ideal solution. -/
theorem raoult_iff_ideal {RT Ω μ₀ pStar p x : ℝ} (hRT : 0 < RT) (hStar : 0 < pStar)
    (hp : 0 < p) (hx : 0 < x) (hx₁ : x < 1)
    (hEquilibrium : regularLiquidPotential RT Ω μ₀ x = idealVapourPotential RT μ₀ pStar p) :
    p = x * pStar ↔ Ω = 0 := by
  sorry

/-- Counterexample: with `RT = Ω = pStar = 1`, `x = 1/2`, the equilibrium pressure is
`exp (1/4) / 2`, not the Raoult value `1/2`. -/
theorem raoult_fails_for_regular_solution :
    regularLiquidPotential 1 1 0 (1 / 2) =
        idealVapourPotential 1 0 1 (1 / 2 * Real.exp (1 / 4)) ∧
      1 / 2 * Real.exp (1 / 4) ≠ (1 / 2 : ℝ) * 1 := by
  sorry

end Coelestis.Thermodynamics
