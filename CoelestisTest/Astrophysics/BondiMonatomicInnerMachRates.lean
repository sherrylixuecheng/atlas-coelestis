import Coelestis.Astrophysics.BondiMonatomicInnerMachRates

/-! # AC-55 · Inner Mach approach at critical and subcritical unit-parameter fluxes -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.Astrophysics

private def unitParameters : BondiPhysicalParameters :=
  ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩

example : ∃ ρ v : ℝ → ℝ, IsBondiMonatomicCriticalFlow unitParameters ρ v ∧
    Tendsto (fun r => (1 - bondiMonatomicFlowMach unitParameters ρ v r) / Real.sqrt r)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℝ)) := by
  obtain ⟨ρ, v, hDensity, hSpeed, hFields, hFlux, hBern, _, _, _⟩ :=
    bondi_monatomic_classical_global_solution unitParameters
  have hFlow : IsBondiMonatomicCriticalFlow unitParameters ρ v :=
    ⟨hDensity, hSpeed, hFields, hFlux, hBern⟩
  exact ⟨ρ, v, hFlow, by
    simpa [unitParameters] using bondi_monatomic_critical_inner_mach_rate unitParameters ρ v hFlow⟩

example : ∃ ρ v : ℝ → ℝ, IsBondiMonatomicFlowAtRate unitParameters (128 / 169 * Real.pi) ρ v ∧
    Tendsto (fun r => ((1 / 2 : ℝ) - bondiMonatomicFlowMach unitParameters ρ v r) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 (13 / 6 : ℝ)) := by
  let C := bondiMonatomicCriticalFlux unitParameters
  have hC : C = Real.pi := by simp [C, bondiMonatomicCriticalFlux, unitParameters]
  obtain ⟨ρ, v, _, hFlow, _, _, _, _, _⟩ :=
    bondi_monatomic_subcritical_classical_global_solution unitParameters (128 / 169)
      (by norm_num) (by norm_num)
  have hSub : 128 / 169 * C < C := by
    rw [hC]
    exact mul_lt_of_lt_one_left Real.pi_pos (by norm_num)
  obtain ⟨m₀, hmPos, hmLt, hm, hRate⟩ :=
    bondi_monatomic_subcritical_inner_mach_rate unitParameters ρ v (128 / 169 * C) hFlow hSub
  obtain ⟨m₁, _, _, hm₁, hCalibration, _, _⟩ :=
    bondi_monatomic_inner_asymptotics unitParameters ρ v (128 / 169 * C) hFlow
  have hmEq : m₀ = m₁ := tendsto_nhds_unique hm hm₁
  change 128 / 169 * C * (m₁ ^ 2 + 3) ^ 2 = 16 * C * m₁ at hCalibration
  rw [← hmEq, hC] at hCalibration
  have hPoly : (2 * m₀ - 1) * (8 * m₀ ^ 3 + 4 * m₀ ^ 2 + 50 * m₀ - 144) = 0 := by
    apply mul_left_cancel₀ Real.pi_pos.ne' (c := 0)
    rw [mul_zero]
    linear_combination (169 / 8 : ℝ) * hCalibration
  have hHalf : m₀ = 1 / 2 := by
    have hmSq : m₀ ^ 2 < 1 := by nlinarith [mul_pos hmPos (sub_pos.mpr hmLt)]
    have hmCube : m₀ ^ 3 < 1 := by nlinarith [mul_pos (sq_pos_of_pos hmPos) (sub_pos.mpr hmLt)]
    have hNeg : 8 * m₀ ^ 3 + 4 * m₀ ^ 2 + 50 * m₀ - 144 < 0 := by linarith
    have h := (mul_eq_zero.mp hPoly).resolve_right hNeg.ne
    linarith
  refine ⟨ρ, v, ?_, ?_⟩
  · rwa [← hC]
  · have hCoefficient :
        unitParameters.c ^ 2 * (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ 2 + 3) /
          (unitParameters.G * unitParameters.M * (1 - (1 / 2 : ℝ) ^ 2)) = 13 / 6 := by
      norm_num [unitParameters]
    rw [hHalf, hCoefficient] at hRate
    exact hRate

end Coelestis.Astrophysics
