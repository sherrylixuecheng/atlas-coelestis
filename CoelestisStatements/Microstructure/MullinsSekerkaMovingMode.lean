import CoelestisStatements.Microstructure.MullinsSekerkaAxisymmetricCurvature
import CoelestisStatements.Microstructure.MullinsSekerkaOneSided

/-!
# MK-12 · Moving-boundary flux of an axisymmetric shape mode

Use a local meridional jet away from the poles. The Gibbs–Thomson residual
fixes the amplitude of the exterior decaying radial factor at the moving
interface. Differentiate the normal velocity including displacement of
the surface and the normal tilt. The base field is radial, so the angular
part of the normal correction vanishes at first order. The harmonic jet
is supplied. This calculation is local and first order.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Exterior radial base concentration. -/
noncomputable def mullinsSekerkaRadialField (Δ Γ R r : ℝ) : ℝ :=
  Δ - (Δ - 2 * Γ / R) * R / r

/-- Concentration correction required by Gibbs–Thomson on the moving interface. -/
noncomputable def mullinsSekerkaMovingResidual (Δ Γ R a b c cotθ t : ℝ) : ℝ :=
  Γ * axisymmetricRadialCurvature (R + t * a) (t * b) (t * c) cotθ -
    mullinsSekerkaRadialField Δ Γ R (R + t * a)

/-- Exterior radial factor normalized to the interfacial correction. -/
noncomputable def mullinsSekerkaMovingField
    (m : ℕ) (Δ Γ R a b c cotθ t r : ℝ) : ℝ :=
  mullinsSekerkaRadialField Δ Γ R r +
    mullinsSekerkaMovingResidual Δ Γ R a b c cotθ t * ((R + t * a) / r) ^ (m + 2)

/-- The moving radial ansatz has the correct Dirichlet trace and radial derivative. -/
theorem mullinsSekerka_moving_boundary_data
    (m : ℕ) (Δ Γ R a b c cotθ t : ℝ) (hs : 0 < R + t * a) :
    let s := R + t * a
    mullinsSekerkaMovingField m Δ Γ R a b c cotθ t s =
      Γ * axisymmetricRadialCurvature s (t * b) (t * c) cotθ ∧
    deriv (mullinsSekerkaMovingField m Δ Γ R a b c cotθ t) s =
      (Δ - 2 * Γ / R) * R / s ^ 2 -
        ((m : ℝ) + 2) / s * mullinsSekerkaMovingResidual Δ Γ R a b c cotθ t := by
  sorry

/-- One-sided velocity with radial and angular concentration-gradient components.
The radial component uses the derivative calculated from the moving radial ansatz. -/
noncomputable def mullinsSekerkaMovingVelocity
    (m : ℕ) (Δ Γ R M a b c cotθ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ :=
  let s := R + t * a
  let p := t * b
  let W := Real.sqrt (s ^ 2 + p ^ 2)
  let K := (Δ - 2 * Γ / R) * R
  M * ((s / W) * (K / s ^ 2 - ((m : ℝ) + 2) / s *
    mullinsSekerkaMovingResidual Δ Γ R a b c cotθ t) - (p / W) * T t)

/-- The moving-boundary first variation gives the axisymmetric shape exponent. -/
theorem mullinsSekerka_moving_velocity_linearization
    (m : ℕ) (Δ Γ R M a b c cotθ : ℝ) (hR : 0 < R)
    (hMode : c + cotθ * b = -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * a)
    (T : ℝ → ℝ) (hT : DifferentiableAt ℝ T 0) (hT0 : T 0 = 0) :
    HasDerivAt (mullinsSekerkaMovingVelocity m Δ Γ R M a b c cotθ T)
      (a * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  sorry

/-- The quadrupole first makes the linearized normal velocity grow. -/
theorem mullinsSekerka_moving_quadrupole_threshold
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧
      0 < deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0) ↔
      14 * Γ / Δ < R := by
  sorry

end Coelestis.Microstructure
