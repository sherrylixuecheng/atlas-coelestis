import Coelestis.QuantumDynamics.MagnusResolventAnalytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! QD-11 · The identity endpoint gives a zero integral and lies in the analytic domain. -/

open scoped unitInterval

namespace Coelestis.QuantumDynamics

example : AnalyticAt ℂ magnusResolventIntegral (1 : ℂ) :=
  analyticAt_magnusResolventIntegral 1 (fun _ => by simp)

example : magnusResolventIntegral (1 : ℂ) = 0 := by
  rw [magnusResolventIntegral_eq 1 (fun _ => by simp)]
  simp

/-- Known answer away from the identity: for `U = 2` in `ℂ` the resolvent integral is
`∫₀¹ (1 + s)⁻¹ ds = log 2`, the principal logarithm of the endpoint. -/
example : magnusResolventIntegral (2 : ℂ) = (Real.log 2 : ℂ) := by
  have hUnit : ∀ s : I, IsUnit (1 + ((s : ℝ) : ℂ) • ((2 : ℂ) - 1)) := fun s => by
    have h0 : (0 : ℝ) ≤ s := s.2.1
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    have hre := congrArg Complex.re h
    norm_num at hre
    linarith
  rw [magnusResolventIntegral_eq 2 hUnit]
  have hpt : ∀ s : I, Ring.inverse (1 + ((s : ℝ) : ℂ) • ((2 : ℂ) - 1)) * ((2 : ℂ) - 1) =
      (((1 + (s : ℝ))⁻¹ : ℝ) : ℂ) := by
    intro s
    simp only [Ring.inverse_eq_inv']
    norm_num
  simp only [hpt]
  rw [integral_complex_ofReal]
  congr 1
  rw [MeasureTheory.integral_subtype (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (fun x : ℝ => (1 + x)⁻¹),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hShift := intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (a := 0) (b := 1) 1
  rw [hShift, integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

end Coelestis.QuantumDynamics
