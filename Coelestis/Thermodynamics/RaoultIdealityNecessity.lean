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
  unfold regularLiquidPotential idealVapourPotential
  have hRatio : 0 < p / pStar := div_pos hp hStar
  have hMul : RT * (Ω / RT * (1 - x) ^ 2) = Ω * (1 - x) ^ 2 := by
    rw [← mul_assoc, mul_div_cancel₀ Ω hRT.ne']
  have hLog : Real.log (x * Real.exp (Ω / RT * (1 - x) ^ 2)) =
      Real.log x + Ω / RT * (1 - x) ^ 2 := by
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor
  · intro h
    have hScaled : RT * Real.log (p / pStar) =
        RT * Real.log (x * Real.exp (Ω / RT * (1 - x) ^ 2)) := by
      rw [hLog, mul_add, hMul]
      linarith
    have hLogs := mul_left_cancel₀ hRT.ne' hScaled
    have hEq := Real.log_injOn_pos (Set.mem_Ioi.mpr hRatio)
      (Set.mem_Ioi.mpr (mul_pos hx (Real.exp_pos _))) hLogs
    exact (div_eq_iff hStar.ne').mp hEq
  · intro h
    have hEq : p / pStar = x * Real.exp (Ω / RT * (1 - x) ^ 2) := (div_eq_iff hStar.ne').mpr h
    rw [hEq, hLog, mul_add, hMul]
    ring

/-- At an interior composition Raoult's law holds exactly for the ideal solution. -/
theorem raoult_iff_ideal {RT Ω μ₀ pStar p x : ℝ} (hRT : 0 < RT) (hStar : 0 < pStar)
    (hp : 0 < p) (hx : 0 < x) (hx₁ : x < 1)
    (hEquilibrium : regularLiquidPotential RT Ω μ₀ x = idealVapourPotential RT μ₀ pStar p) :
    p = x * pStar ↔ Ω = 0 := by
  have hPressure := (regular_solution_pressure_iff hRT hStar hp hx).mp hEquilibrium
  have hSq : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hx₁).ne'
  constructor
  · intro hRaoult
    have h1 : (x * pStar) * Real.exp (Ω / RT * (1 - x) ^ 2) = (x * pStar) * 1 := by
      calc
        _ = x * Real.exp (Ω / RT * (1 - x) ^ 2) * pStar := by ring
        _ = p := hPressure.symm
        _ = (x * pStar) * 1 := by rw [hRaoult, mul_one]
    have h2 := mul_left_cancel₀ (mul_pos hx hStar).ne' h1
    have h3 : Ω / RT * (1 - x) ^ 2 = 0 := Real.exp_injective (h2.trans Real.exp_zero.symm)
    have h4 := (mul_eq_zero.mp h3).resolve_right hSq
    exact (div_eq_zero_iff.mp h4).resolve_right hRT.ne'
  · intro hΩ
    rw [hPressure, hΩ]
    simp

/-- Counterexample: with `RT = Ω = pStar = 1`, `x = 1/2`, the equilibrium pressure is
`exp (1/4) / 2`, not the Raoult value `1/2`. -/
theorem raoult_fails_for_regular_solution :
    regularLiquidPotential 1 1 0 (1 / 2) =
        idealVapourPotential 1 0 1 (1 / 2 * Real.exp (1 / 4)) ∧
      1 / 2 * Real.exp (1 / 4) ≠ (1 / 2 : ℝ) * 1 := by
  constructor
  · rw [regular_solution_pressure_iff one_pos one_pos
      (mul_pos (by norm_num) (Real.exp_pos _)) (by norm_num)]
    norm_num
  · intro h
    have hExp : (1 : ℝ) < Real.exp (1 / 4) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith

end Coelestis.Thermodynamics
