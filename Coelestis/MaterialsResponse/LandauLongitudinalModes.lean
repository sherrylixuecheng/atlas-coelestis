import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Longitudinal mode integration of the Landau grand potential (MR-21)

At zero temperature, use units with longitudinal kinetic energy k². For
transverse energy e below the chemical potential μ, the occupied longitudinal
momentum interval is [−√(μ−e),√(μ−e)]. Integrate the reduced pressure over
this interval, then sum the occupied Landau modes. Constants from momentum
measure and Landau degeneracy can be reinstated multiplicatively. The
small-field asymptotic of the resulting midpoint sum is separate.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- Longitudinal pressure contribution of a single occupied transverse level. -/
theorem landau_longitudinal_mode (E : ℝ) (hE : 0 ≤ E) :
    (∫ k in (-Real.sqrt E)..(Real.sqrt E), E - k^2) = (4 / 3 : ℝ) * E * Real.sqrt E := by
  rw [intervalIntegral.integral_sub ((continuous_const : Continuous fun _ : ℝ => E).intervalIntegrable _ _)
    ((show Continuous fun k : ℝ => k^2 by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  nlinarith only [Real.sq_sqrt hE, congrArg (fun x : ℝ => x * Real.sqrt E) (Real.sq_sqrt hE)]

/-- Exact reduction of the three-dimensional occupied-mode pressure to a
midpoint sum. Here h is the level spacing, and m counts occupied levels. -/
theorem landau_longitudinal_mode_sum (μ h : ℝ) (m : ℕ)
    (hFilled : ∀ j ∈ Finset.range m, 0 ≤ μ - ((j : ℝ) + 1 / 2) * h) :
    let E := fun j : ℕ => μ - ((j : ℝ) + 1 / 2) * h
    h * (∑ j ∈ Finset.range m, ∫ k in (-Real.sqrt (E j))..(Real.sqrt (E j)), E j - k^2) =
      (4 / 3 : ℝ) * h * ∑ j ∈ Finset.range m, E j * Real.sqrt (E j) := by
  intro E
  rw [mul_comm (4 / 3 : ℝ) h, mul_assoc]
  apply congrArg (fun z : ℝ => h * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [landau_longitudinal_mode (E j) (hFilled j hj)]
  ring

end Coelestis.MaterialsResponse
