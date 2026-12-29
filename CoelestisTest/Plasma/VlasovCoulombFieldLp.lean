import CoelestisStatements.Plasma.VlasovCoulombFieldLp

/-! A radial known answer and an integrable power-singular density for PL-111. -/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Metric Set

example :
    (∫ z : VlasovVelocity3 in ball 0 1, ‖vlasovCoulombKernel z‖ ^ (4 / 3 : ℝ)) =
      12 * Real.pi := by
  rw [(vlasov_coulomb_kernel_ball_rpow 1 (4 / 3) (by norm_num) (by norm_num)).2]
  norm_num [Real.one_rpow]
  ring

/-- The unit-ball cutoff of the inverse square root of the radius is in L¹ and L⁴. -/
example (x : VlasovVelocity3) :
    let ρ := (ball (0 : VlasovVelocity3) 1).indicator (fun z => ‖z‖ ^ (-(1 / 2 : ℝ)))
    Integrable (fun y => ρ y • vlasovCoulombKernel (x - y)) := by
  let S := ball (0 : VlasovVelocity3) 1
  let ρ := S.indicator (fun z => ‖z‖ ^ (-(1 / 2 : ℝ)))
  have hS : MeasurableSet S := measurableSet_ball
  have hPower (a : ℝ) (ha : a < 3) :
      IntegrableOn (fun z : VlasovVelocity3 => ‖z‖ ^ (-a)) S := by
    have hDim : Module.finrank ℝ VlasovVelocity3 = 3 := by simp [VlasovVelocity3]
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := a)
      (by rw [hDim]; decide) (by rwa [hDim]) ?_ (measurable_norm.pow_const _).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul]
  have hMass : Integrable ρ := by
    exact (hPower (1 / 2) (by norm_num)).integrable_indicator hS
  have hFourth :
      (fun z => ‖ρ z‖ ^ (4 : ℝ)) = S.indicator (fun z => ‖z‖ ^ (-2 : ℝ)) := by
    funext z
    dsimp only [ρ]
    by_cases hz : z ∈ S
    · simp only [indicator_of_mem hz]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), ← Real.rpow_mul (norm_nonneg z)]
      norm_num
    · simp only [indicator_of_notMem hz, norm_zero, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  have hLp : MemLp ρ (ENNReal.ofReal 4) := by
    apply (integrable_norm_rpow_iff hMass.aestronglyMeasurable
      (by norm_num) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), hFourth]
    exact (hPower 2 (by norm_num)).integrable_indicator hS
  exact (vlasov_coulomb_field_lp ρ x 4 1 (by norm_num) one_pos hMass hLp).1

end Coelestis.Plasma
