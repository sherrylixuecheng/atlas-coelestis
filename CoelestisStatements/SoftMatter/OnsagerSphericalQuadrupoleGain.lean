import CoelestisStatements.SoftMatter.OnsagerQuadrupoleKernel
import CoelestisStatements.SoftMatter.OnsagerIsotropicKernel
import CoelestisStatements.SoftMatter.OnsagerQuadrupoleTrial
import Mathlib

/-!
# PS-13 · The spherical quadrupole interaction gain

Rotate local polar coordinates so that the test rod is the polar axis.
The cosine relative to the nematic director is c cos θ + s sin θ cos φ,
where c²+s²=1. Azimuthal averaging of P₂ factors into two P₂ values;
combining the result with the polar moment of the slender-rod kernel
gives the exact spherical interaction of the quadrupolar trial.
This computes its interaction gain over isotropy. Phase coexistence and
classification of minimizers remain separate.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

/-- Azimuth average of the quadrupole of a rotated polar direction. -/
theorem onsager_quadrupole_azimuth_average (c s θ : ℝ) (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
      (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi) =
        onsagerTrialQuadrupole c * onsagerTrialQuadrupole (Real.cos θ) := by
  let a := c * Real.cos θ
  let b := s * Real.sin θ
  let A := (3 * a ^ 2 - 1) / 2
  let B := 3 * a * b
  let C := 3 * b ^ 2 / 2
  have hEq : (fun φ => onsagerTrialQuadrupole (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) =
      fun φ => A + B * Real.cos φ + C * Real.cos φ ^ 2 := by
    funext φ
    simp only [A, B, C, a, b, onsagerTrialQuadrupole]
    ring
  have hB := (Real.continuous_cos.const_mul B).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hC := ((Real.continuous_cos.pow 2).const_mul C).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hAB : IntervalIntegrable (fun φ => A + B * Real.cos φ) MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.add (Real.continuous_cos.const_mul B)).intervalIntegrable _ _
  have hC' : IntervalIntegrable (fun φ => C * Real.cos φ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) := hC
  rw [hEq, intervalIntegral.integral_add hAB hC',
    intervalIntegral.integral_add intervalIntegrable_const hB]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_cos, integral_cos_sq]
  have hs : Real.sin (2 * Real.pi) = 0 := by
    simpa using Real.sin_int_mul_pi 2
  simp only [hs, Real.sin_zero, sub_self, mul_zero, zero_sub, sub_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul]
  have hS : s ^ 2 = 1 - c ^ 2 := by linarith
  have hθ : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq θ]
  dsimp [A, C, a, b, onsagerTrialQuadrupole]
  rw [mul_pow s (Real.sin θ) 2, hS, hθ]
  field_simp [Real.pi_ne_zero] <;> ring

/-- Axisymmetric trial's excluded-volume convolution evaluated on the test rod. -/
theorem onsager_trial_excluded_volume_at (L D c s : ℝ) (hUnit : c ^ 2 + s ^ 2 = 1) :
    (∫ θ in (0 : ℝ)..Real.pi,
      (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
        (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
          (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) =
        Real.pi * L ^ 2 * D / 2 - (Real.pi * L ^ 2 * D / 16) * onsagerTrialQuadrupole c := by
  let K := fun θ : ℝ => (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2)
  let F := fun θ : ℝ => K θ * onsagerTrialQuadrupole (Real.cos θ)
  have hK : Continuous K := by unfold K; fun_prop
  have hF : Continuous F := by unfold F K onsagerTrialQuadrupole; fun_prop
  have hEq : (fun θ : ℝ => K θ *
      (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
        (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) =
      fun θ => K θ + onsagerTrialQuadrupole c * F θ := by
    funext θ
    rw [onsager_quadrupole_azimuth_average c s θ hUnit]
    unfold F
    ring
  change (∫ θ in (0 : ℝ)..Real.pi, K θ *
      (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
        (c * Real.cos θ + s * Real.sin θ * Real.cos φ)) / (2 * Real.pi))) = _
  rw [hEq, intervalIntegral.integral_add (hK.intervalIntegrable _ _)
    ((hF.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  have hFInt : (∫ θ in (0 : ℝ)..Real.pi, F θ) = -(Real.pi * L ^ 2 * D) / 16 :=
    onsager_quadrupole_excluded_volume L D
  rw [hFInt, show (∫ θ in (0 : ℝ)..Real.pi, K θ) = _ from onsager_isotropic_excluded_volume L D]
  ring

/-- The ordered trial lowers the mean pair excluded volume by πL²D/80. -/
theorem onsager_trial_pair_excluded_volume (L D : ℝ) :
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x / 2 *
      (∫ θ in (0 : ℝ)..Real.pi,
        (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
          (1 + (∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
            (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi)))) =
      Real.pi * L ^ 2 * D / 2 - Real.pi * L ^ 2 * D / 80 := by
  obtain ⟨_, hNorm, hMoment, _⟩ := onsager_quadrupole_trial_beats_isotropy 1 (by norm_num)
  let C := Real.pi * L ^ 2 * D / 2
  let β := Real.pi * L ^ 2 * D / 16
  let f := onsagerQuadrupoleTrial
  have hf : Continuous f := by unfold f onsagerQuadrupoleTrial onsagerTrialQuadrupole; fun_prop
  have hP : Continuous onsagerTrialQuadrupole := by unfold onsagerTrialQuadrupole; fun_prop
  calc
    _ = ∫ x in (-1 : ℝ)..1, C * (f x / 2) - β * (f x * onsagerTrialQuadrupole x / 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      have hSq : 0 ≤ 1 - x ^ 2 :=
        by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ 1 + x)]
      have hUnit : x ^ 2 + Real.sqrt (1 - x ^ 2) ^ 2 = 1 := by
        rw [Real.sq_sqrt hSq]
        ring
      dsimp only []
      rw [onsager_trial_excluded_volume_at L D x _ hUnit]
      unfold C β f
      ring
    _ = _ := by
      have hBeta : IntervalIntegrable (fun x => β * (f x * onsagerTrialQuadrupole x / 2))
          MeasureTheory.volume (-1) 1 :=
        (((hf.mul hP).div_const 2).const_mul β).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (((hf.div_const 2).const_mul C).intervalIntegrable _ _) hBeta]
      simp only [intervalIntegral.integral_const_mul, f, hNorm, hMoment, mul_one]
      dsimp [C, β]
      ring

end Coelestis.SoftMatter
