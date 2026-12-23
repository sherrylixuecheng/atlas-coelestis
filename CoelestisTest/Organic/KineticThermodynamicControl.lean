import Coelestis.Organic.KineticThermodynamicControl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for kinetic versus thermodynamic control

1. **Non-vacuity of the kinetic results**: with `k₁ = 2`, `k₂ = 1`, the trajectory
   `[A] = e^{−3t}`, `[B] = (2/3)(1 − e^{−3t})`, `[C] = (1/3)(1 − e^{−3t})` satisfies every
   hypothesis; at `t = 1` the theorem gives `[B]/[C] = 2` and `3[B] = 2(1 − e^{−3})`.
2. **Known answer, thermodynamic control**: `k₁ = 2`, `k₋₁ = k₂ = k₋₂ = 1` and
   `(a, b, c) = (1, 2, 1)` is stationary, and the product ratio is `K_B/K_C = 2`.
3. **Kinetic and thermodynamic products differ**: `k₁ = 1`, `k₂ = 10`, `k₋₁ = 1/100`,
   `k₋₂ = 1` give kinetic ratio `[B]/[C] = k₁/k₂ = 1/10 < 1` but equilibrium ratio
   `K_B/K_C = 100/10 = 10 > 1`, attained at the stationary state `(1, 100, 10)`.
-/

namespace Coelestis.Organic.KineticThermodynamicControlTest

open Coelestis.Organic Real

/-- Reactant. -/
private noncomputable def A₁ (t : ℝ) : ℝ := exp (-3 * t)
/-- Product `B`. -/
private noncomputable def B₁ (t : ℝ) : ℝ := 2 / 3 * (1 - exp (-3 * t))
/-- Product `C`. -/
private noncomputable def C₁ (t : ℝ) : ℝ := 1 / 3 * (1 - exp (-3 * t))

private theorem hasDerivAt_decay (x : ℝ) :
    HasDerivAt (fun s => exp (-3 * s)) (exp (-3 * x) * (-3)) x := by
  simpa using ((hasDerivAt_id x).const_mul (-3 : ℝ)).exp

private theorem hA : ∀ t, HasDerivAt A₁ (-(2 + 1) * A₁ t) t := by
  intro t
  have e : -(2 + 1) * A₁ t = exp (-3 * t) * (-3) := by
    simp only [A₁]; ring
  rw [e]
  exact hasDerivAt_decay t

private theorem hB : ∀ t, HasDerivAt B₁ (2 * A₁ t) t := by
  intro t
  have h : HasDerivAt B₁ _ t := ((hasDerivAt_decay t).const_sub 1).const_mul (2 / 3 : ℝ)
  convert h using 1
  simp only [A₁]; ring

private theorem hC : ∀ t, HasDerivAt C₁ (1 * A₁ t) t := by
  intro t
  have h : HasDerivAt C₁ _ t := ((hasDerivAt_decay t).const_sub 1).const_mul (1 / 3 : ℝ)
  convert h using 1
  simp only [A₁]; ring

/-- Test 1. -/
example : B₁ 1 / C₁ 1 = 2 ∧ (2 + 1) * B₁ 1 = 2 * (A₁ 0 - A₁ 1) := by
  have hB0 : B₁ 0 = 0 := by simp [B₁]
  have hC0 : C₁ 0 = 0 := by simp [C₁]
  have hC1 : C₁ 1 ≠ 0 := by
    have : exp (-3 * (1 : ℝ)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    apply ne_of_gt
    simp only [C₁]
    exact mul_pos (by norm_num) (by linarith)
  refine ⟨?_, kineticControl_fraction hA hB hB0 1⟩
  rw [kineticControl_div hB hC hB0 hC0 one_ne_zero hC1]
  norm_num

/-- Test 2. -/
example : competingRates 2 1 1 1 1 2 1 = 0 ∧ (2 : ℝ) / 1 = (2 / 1) / (1 / 1) := by
  have hStat : competingRates 2 1 1 1 1 2 1 = 0 := by
    simp only [competingRates, Prod.mk_eq_zero]; norm_num
  exact ⟨hStat, thermodynamicControl_ratio (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hStat⟩

/-- Test 3: the faster-formed product is not the more stable one. -/
example : (1 : ℝ) / 10 < 1 ∧ 1 < ((1 : ℝ) / (1 / 100)) / (10 / 1) ∧
    competingRates 1 (1 / 100) 10 1 1 100 10 = 0 ∧
    (100 : ℝ) / 10 = ((1 : ℝ) / (1 / 100)) / (10 / 1) := by
  have hStat : competingRates 1 (1 / 100) 10 1 1 100 10 = 0 := by
    simp only [competingRates, Prod.mk_eq_zero]; norm_num
  refine ⟨by norm_num, by norm_num, hStat, ?_⟩
  exact thermodynamicControl_ratio (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hStat

end Coelestis.Organic.KineticThermodynamicControlTest
