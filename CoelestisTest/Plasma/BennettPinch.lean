import Coelestis.Plasma.BennettPinch
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for PL-04 · Bennett pinch relation

1. **Known answer**: a uniform current density `J₀` encloses `I(r) = π J₀ r²` and produces the
   field `B(r) = μ₀ J₀ r / 2` for `r > 0`; a uniform density `n₀` on radius `a` has line density
   `N = π a² n₀`.
2. **The hypotheses can hold together** (not vacuous): for uniform `J₀` the parabolic pressure
   `p(r) = μ₀ J₀² (a² − r²) / 4`, with `n = p / (k_B (T_e + T_i))` at `k_B = T_e = T_i = 1`,
   satisfies every hypothesis of `bennett_relation` (continuity, radial balance `p' = −J B`,
   `p(a) = 0`, equation of state).
3. **Known answer through the theorem**: for that profile `∫₀^a p 2π r dr = μ₀ π J₀² a⁴ / 8`,
   and `pinch_pressure_integral` reproduces it from `μ₀ I(a)² / (8π)` with `I(a) = π J₀ a²`.
-/

namespace Coelestis.Plasma.Test

open Coelestis.Plasma Set Real

/-- Test 1a: the current enclosed by a uniform current density is `π J₀ r²`. -/
theorem enclosedCurrent_const (J₀ r : ℝ) : enclosedCurrent (fun _ => J₀) r = π * J₀ * r ^ 2 := by
  show 2 * π * ∫ s in (0 : ℝ)..r, J₀ * s = _
  rw [intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Test 1b: its azimuthal field is `μ₀ J₀ r / 2` (for `r ≠ 0`). -/
theorem azimuthalField_const (μ₀ J₀ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    azimuthalField μ₀ (fun _ => J₀) r = μ₀ * J₀ * r / 2 := by
  rw [azimuthalField, enclosedCurrent_const]
  field_simp [Real.pi_ne_zero]

/-- Test 1c: a uniform density `n₀` on radius `a` has line density `π a² n₀`. -/
example (n₀ a : ℝ) : lineDensity (fun _ => n₀) a = π * a ^ 2 * n₀ := by
  have hfun : (fun r : ℝ => n₀ * (2 * π * r)) = fun r => (2 * π * n₀) * r := by funext r; ring
  rw [lineDensity, hfun, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- The parabolic pressure profile of a uniform-current pinch. -/
noncomputable def pUniform (μ₀ J₀ a : ℝ) (r : ℝ) : ℝ := μ₀ * J₀ ^ 2 * (a ^ 2 - r ^ 2) / 4

theorem pUniform_balance (μ₀ J₀ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pUniform μ₀ J₀ a) (-((fun _ => J₀) r * azimuthalField μ₀ (fun _ => J₀) r)) r := by
  have h := (((hasDerivAt_id r).pow 2).const_sub (a ^ 2)).const_mul (μ₀ * J₀ ^ 2) |>.div_const 4
  convert h using 1
  · funext x; simp [pUniform, mul_assoc]
  · rw [azimuthalField_const μ₀ J₀ hr.ne']
    simp
    ring

/-- Test 2: all hypotheses of `bennett_relation` hold for the uniform-current pinch
(`k_B = T_e = T_i = 1`, so `n = p / 2`). -/
example (μ₀ J₀ a : ℝ) :
    ContinuousOn (fun _ => J₀) (Icc 0 a) ∧ ContinuousOn (pUniform μ₀ J₀ a) (Icc 0 a) ∧
    (∀ r ∈ Ioo 0 a, HasDerivAt (pUniform μ₀ J₀ a)
      (-((fun _ => J₀) r * azimuthalField μ₀ (fun _ => J₀) r)) r) ∧
    pUniform μ₀ J₀ a a = 0 ∧
    (∀ r ∈ Icc 0 a, pUniform μ₀ J₀ a r = (fun r => pUniform μ₀ J₀ a r / 2) r * 1 * (1 + 1)) := by
  refine ⟨continuousOn_const, ?_, fun r hr => pUniform_balance μ₀ J₀ a hr.1, ?_, fun r _ => ?_⟩
  · unfold pUniform; fun_prop
  · simp [pUniform]
  · ring

/-- Test 3: for the uniform-current pinch, `pinch_pressure_integral` gives the directly computed
value `∫₀^a p 2π r dr = μ₀ π J₀² a⁴ / 8`. -/
example (μ₀ J₀ a : ℝ) (ha : 0 ≤ a) :
    ∫ r in (0 : ℝ)..a, pUniform μ₀ J₀ a r * (2 * π * r) = μ₀ * π * J₀ ^ 2 * a ^ 4 / 8 := by
  rw [pinch_pressure_integral ha (fun _ => J₀) (pUniform μ₀ J₀ a) continuousOn_const
    (by unfold pUniform; fun_prop) (fun r hr => pUniform_balance μ₀ J₀ a hr.1)
    (by simp [pUniform]), enclosedCurrent_const]
  field_simp [Real.pi_ne_zero]

/-- Test 3b: the same value by direct integration of the polynomial `p(r) 2π r`, independent of
the theorem. -/
example (μ₀ J₀ a : ℝ) :
    ∫ r in (0 : ℝ)..a, pUniform μ₀ J₀ a r * (2 * π * r) = μ₀ * π * J₀ ^ 2 * a ^ 4 / 8 := by
  have hfun : (fun r => pUniform μ₀ J₀ a r * (2 * π * r)) =
      fun r => (μ₀ * J₀ ^ 2 * π * a ^ 2 / 2) * r ^ 1 - (μ₀ * J₀ ^ 2 * π / 2) * r ^ 3 := by
    funext r; simp only [pUniform]; ring
  rw [hfun, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · ring
  all_goals exact (continuous_const.mul (continuous_pow _)).intervalIntegrable (μ := MeasureTheory.volume) _ _

end Coelestis.Plasma.Test
