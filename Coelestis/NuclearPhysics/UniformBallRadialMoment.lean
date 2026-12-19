import ForMathlib.Analysis.SphereIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# NP-26 · Uniform-ball radial multipole factor

For a uniform probability distribution on a three-dimensional ball of
positive radius R, the radial measure has density proportional to r².
The polar integral formula reduces the ℓ-th moment to the ratio of two
elementary integrals. Squaring the moment and integrating the squared
angular profile with integral of its square equal to 1/(4π) gives the corresponding
angularly integrated factor. The angular normalization is supplied
as a hypothesis. This is a geometric moment calculation.
-/

namespace Coelestis.NuclearPhysics

open MeasureTheory Set Metric

/-- Mean of r^ℓ under normalized uniform volume on the three-dimensional ball. -/
noncomputable def uniformBallRadialMoment (R : ℝ) (ℓ : ℕ) : ℝ :=
  (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x‖ ^ ℓ) /
    (∫ _ in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, (1 : ℝ))

private theorem integral_ball_radius_pow {R : ℝ} (hR : 0 ≤ R) (ℓ : ℕ) :
    (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ‖x‖ ^ ℓ) =
      (4 * Real.pi) * (∫ r in 0..R, r ^ 2 * r ^ ℓ) := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  have hRadial : (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).indicator
      (fun x => ‖x‖ ^ ℓ) = (fun x => (Iic R).indicator (fun r => r ^ ℓ) ‖x‖) := by
    funext x
    simp [indicator, mem_closedBall, dist_zero_right]
  rw [hRadial, ForMathlib.integral_radial_fin_three, intervalIntegral.integral_of_le hR]
  have hInd : (fun r : ℝ => r ^ 2 * (Iic R).indicator (fun x => x ^ ℓ) r) =
      (Iic R).indicator (fun r => r ^ 2 * r ^ ℓ) := by
    funext r
    by_cases hr : r ≤ R <;> simp [indicator, hr]
  rw [hInd, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rw [inter_comm (Iic R) (Ioi 0), Ioi_inter_Iic]

/-- The ℓ-th radial moment is 3R^ℓ/(ℓ+3). -/
theorem uniform_ball_radial_moment {R : ℝ} (hR : 0 < R) (ℓ : ℕ) :
    uniformBallRadialMoment R ℓ = 3 * R ^ ℓ / (ℓ + 3) := by
  have h₀ := integral_ball_radius_pow hR.le 0
  simp only [pow_zero, mul_one] at h₀
  rw [uniformBallRadialMoment, integral_ball_radius_pow hR.le ℓ, h₀]
  have hPow : (fun r : ℝ => r ^ 2 * r ^ ℓ) = (fun r => r ^ (ℓ + 2)) := by
    funext r
    rw [pow_add, mul_comm]
  simp only [hPow, integral_pow, zero_pow (by omega : ℓ + 2 + 1 ≠ 0),
    zero_pow (by decide : 2 + 1 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_ofNat]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hℓ : (ℓ : ℝ) + 2 + 1 ≠ 0 := by positivity
  have hℓ' : (ℓ : ℝ) + 3 ≠ 0 := by positivity
  rw [show ℓ + 2 + 1 = ℓ + 3 by omega, pow_add]
  field_simp [hπ, hR.ne', hℓ, hℓ']
  ring

/-- The angular integral of the squared product under the supplied normalization. -/
theorem uniform_ball_angular_radial_factor {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Y : Ω → ℝ) {R : ℝ} (hR : 0 < R) (ℓ : ℕ)
    (hAngular : ∫ ω, (Y ω) ^ 2 ∂ν = 1 / (4 * Real.pi)) :
    (∫ ω, (uniformBallRadialMoment R ℓ * Y ω) ^ 2 ∂ν) =
      (1 / (4 * Real.pi)) * (3 / (ℓ + 3)) ^ 2 * R ^ (2 * ℓ) := by
  simp_rw [mul_pow]
  rw [integral_const_mul, hAngular, uniform_ball_radial_moment hR,
    Nat.mul_comm 2 ℓ, pow_mul]
  ring

end Coelestis.NuclearPhysics
