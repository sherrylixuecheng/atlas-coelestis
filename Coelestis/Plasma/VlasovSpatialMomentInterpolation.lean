import Coelestis.Plasma.VlasovCoulombKernelMoment

/-!
# PL-15 · Lions–Perthame spatial moment interpolation

At each spatial point, balance the bounded phase-space density contribution
in a velocity ball against the tail controlled by the mth velocity moment.
The resulting density bound has the moment exponent 3/(m+3). Integrating
its power (m+3)/3 converts an integrable spatial moment into an integral
bound on the density power. Positivity of each moment is needed only in
the radius choice. The kinetic evolution of the full moment is a separate step.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

/-- A pointwise density power is bounded linearly by the local velocity moment. -/
theorem vlasov_density_power_le_local_moment (f : VlasovVelocity3 → ℝ) (M : ℝ)
    (m : ℕ) (hM : 0 < M) (hf0 : ∀ v, 0 ≤ f v) (hfM : ∀ v, f v ≤ M)
    (hf : Integrable f) (hm : Integrable (fun v => ‖v‖ ^ m * f v))
    (hmPos : 0 < ∫ v, ‖v‖ ^ m * f v) :
    (∫ v, f v) ^ (((m : ℝ) + 3) / 3) ≤
      (2 * (4 * Real.pi / 3) * M) ^ (((m : ℝ) + 3) / 3) *
        ((∫ v, ‖v‖ ^ m * f v) / ((4 * Real.pi / 3) * M)) := by
  let A : ℝ := (4 * Real.pi / 3) * M
  let B : ℝ := ∫ v, ‖v‖ ^ m * f v
  let R : ℝ := (B / A) ^ (((m : ℝ) + 3)⁻¹)
  have hA : 0 < A := by dsimp [A]; positivity
  have hR : 0 < R := Real.rpow_pos_of_pos (div_pos hmPos hA) _
  have hDegree : (m : ℝ) + 3 ≠ 0 := by positivity
  have hPower : R ^ (m + 3 : ℕ) = B / A := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hmPos.le hA.le)]
    push_cast
    rw [inv_mul_cancel₀ hDegree, Real.rpow_one]
  have hFar : B / R ^ m = A * R ^ 3 := by
    apply (div_eq_iff (pow_ne_zero m hR.ne')).mpr
    rw [mul_assoc, ← pow_add, add_comm (3 : ℕ), hPower]
    field_simp
  have hBound := vlasov_density_velocity_split f R M m hR hM.le hf0 hfM hf hm
  change (∫ v, f v) ≤ A * R ^ 3 + B / R ^ m at hBound
  rw [hFar, ← two_mul] at hBound
  have hId : (R ^ (3 : ℕ)) ^ (((m : ℝ) + 3) / 3) = B / A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    convert hPower using 1
    rw [← Real.rpow_natCast]
    push_cast
    ring_nf
  rw [mul_assoc (2 : ℝ) (4 * Real.pi / 3) M]
  change (∫ v, f v) ^ (((m : ℝ) + 3) / 3) ≤ (2 * A) ^ (((m : ℝ) + 3) / 3) * (B / A)
  calc
    _ ≤ (2 * (A * R ^ 3)) ^ (((m : ℝ) + 3) / 3) :=
      Real.rpow_le_rpow (integral_nonneg hf0) hBound (by positivity)
    _ = _ := by rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity), hId]

/-- Integrating the interpolation bound yields control of the full density power. -/
theorem vlasov_spatial_density_power_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ J : X → ℝ) (p A : ℝ) (hA : 0 ≤ A)
    (hJ : Integrable J μ) (hρ : AEStronglyMeasurable (fun x => ρ x ^ p) μ)
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ ρ x) (hBound : ∀ᵐ x ∂μ, ρ x ^ p ≤ A * J x) :
    Integrable (fun x => ρ x ^ p) μ ∧
      (∫ x, ρ x ^ p ∂μ) ≤ A * ∫ x, J x ∂μ := by
  have hInt : Integrable (fun x => ρ x ^ p) μ :=
    (hJ.const_mul A).mono' hρ (by
      filter_upwards [hNonneg, hBound] with x hx h
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx p)] using h)
  refine ⟨hInt, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hInt (hJ.const_mul A) hBound

end Coelestis.Plasma
