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

/-- The ℓ-th radial moment is 3R^ℓ/(ℓ+3). -/
theorem uniform_ball_radial_moment {R : ℝ} (hR : 0 < R) (ℓ : ℕ) :
    uniformBallRadialMoment R ℓ = 3 * R ^ ℓ / (ℓ + 3) := by
  sorry

/-- The angular integral of the squared product under the supplied normalization. -/
theorem uniform_ball_angular_radial_factor {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (Y : Ω → ℝ) {R : ℝ} (hR : 0 < R) (ℓ : ℕ)
    (hAngular : ∫ ω, (Y ω) ^ 2 ∂ν = 1 / (4 * Real.pi)) :
    (∫ ω, (uniformBallRadialMoment R ℓ * Y ω) ^ 2 ∂ν) =
      (1 / (4 * Real.pi)) * (3 / (ℓ + 3)) ^ 2 * R ^ (2 * ℓ) := by
  sorry

end Coelestis.NuclearPhysics
