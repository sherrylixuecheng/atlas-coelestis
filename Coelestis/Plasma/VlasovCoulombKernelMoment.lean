import Mathlib

/-!
# PL-15 · Three-dimensional Coulomb kernel and velocity moment splitting

The inverse-square kernel is integrable on a three-dimensional ball:
polar coordinates give the exact integral 4πR. Independently, split a
nonnegative velocity profile into a ball and its complement. A pointwise
phase-space bound controls the interior mass and a positive velocity
moment controls the tail. Both estimates are for a fixed phase-space
slice and make no time-propagation or global-existence claim.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Metric MeasureTheory Set Filter

abbrev VlasovVelocity3 := EuclideanSpace ℝ (Fin 3)

private theorem vlasov_coulomb_radial_factor {s : ℝ} (hs : 0 < s) :
    s ^ 2 * (s ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hs.ne')

/-- Exact local integrability of the Coulomb kernel norm in three dimensions. -/
theorem vlasov_coulomb_kernel_ball (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun v : VlasovVelocity3 => (‖v‖ ^ 2)⁻¹) (ball 0 R) ∧
      (∫ v : VlasovVelocity3 in ball 0 R, (‖v‖ ^ 2)⁻¹) = 4 * Real.pi * R := by
  let f : ℝ → ℝ := fun s => (s ^ 2)⁻¹
  have hFin : Module.finrank ℝ VlasovVelocity3 = 3 := by simp [VlasovVelocity3]
  constructor
  · apply (integrableOn_fun_norm_addHaar (volume : Measure VlasovVelocity3) (f := f)).mpr
    rw [hFin]
    refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mpr
      (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioo]))
    intro s hs
    simpa [f, smul_eq_mul] using vlasov_coulomb_radial_factor hs.1
  · rw [← integral_indicator measurableSet_ball]
    have hEq : (ball (0 : VlasovVelocity3) R).indicator (fun v => (‖v‖ ^ 2)⁻¹) =
        fun v => (Iio R).indicator f ‖v‖ := by
      funext v
      simp [indicator, mem_ball_zero_iff, f]
    rw [hEq, integral_fun_norm_addHaar (volume : Measure VlasovVelocity3), hFin]
    have hRadial :
        (∫ s in Ioi (0 : ℝ), s ^ (3 - 1) • (Iio R).indicator f s) = R := by
      calc
        _ = ∫ s in Ioi (0 : ℝ), (Ioo 0 R).indicator (fun _ => (1 : ℝ)) s := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          by_cases hsr : s < R
          · simpa [indicator, hsr, show 0 < s from hs, f] using vlasov_coulomb_radial_factor hs
          · simp [indicator, hsr]
        _ = R := by
          rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
            setIntegral_const]
          simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hR.le]
    rw [hRadial]
    norm_num [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 from by positivity), nsmul_eq_mul,
      smul_eq_mul] <;> ring

/-- Pointwise spatial density bound for a phase-space slice with bounded height and a finite moment. -/
theorem vlasov_density_velocity_split (f : VlasovVelocity3 → ℝ) (R M : ℝ) (m : ℕ)
    (hR : 0 < R) (hM : 0 ≤ M) (hf0 : ∀ v, 0 ≤ f v) (hfM : ∀ v, f v ≤ M)
    (hf : Integrable f) (hm : Integrable (fun v => ‖v‖ ^ m * f v)) :
    (∫ v, f v) ≤ (4 * Real.pi / 3) * M * R ^ 3 +
      (∫ v, ‖v‖ ^ m * f v) / R ^ m := by
  let S := ball (0 : VlasovVelocity3) R
  have hS : MeasurableSet S := measurableSet_ball
  have hNear : (∫ v in S, f v) ≤ (4 * Real.pi / 3) * M * R ^ 3 := by
    calc
      _ ≤ ∫ _ in S, M := setIntegral_mono_on hf.integrableOn
        (integrableOn_const (by unfold S; rw [EuclideanSpace.volume_ball_fin_three]; finiteness)) hS
        (fun v _ => hfM v)
      _ = _ := by
        rw [setIntegral_const]
        simp [S, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
          ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 from by positivity), smul_eq_mul]
        ring
  have hFar : (∫ v in Sᶜ, f v) ≤ (∫ v, ‖v‖ ^ m * f v) / R ^ m := by
    calc
      _ ≤ ∫ v in Sᶜ, (‖v‖ ^ m * f v) / R ^ m := by
        apply setIntegral_mono_on hf.integrableOn (hm.div_const (R ^ m)).integrableOn hS.compl
        intro v hv
        have hvR : R ≤ ‖v‖ := le_of_not_gt (by simpa [S, mem_ball_zero_iff] using hv)
        apply (le_div_iff₀ (pow_pos hR m)).mpr
        rw [mul_comm (f v)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hvR _) (hf0 v)
      _ = (∫ v in Sᶜ, ‖v‖ ^ m * f v) / R ^ m := by rw [integral_div]
      _ ≤ _ := div_le_div_of_nonneg_right
        (setIntegral_le_integral hm (Eventually.of_forall fun v => mul_nonneg (by positivity) (hf0 v)))
        (pow_nonneg hR.le _)
  rw [← integral_add_compl hS hf]
  exact add_le_add hNear hFar

end Coelestis.Plasma
