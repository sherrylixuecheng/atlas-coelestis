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
  dsimp only
  constructor
  · unfold mullinsSekerkaMovingField mullinsSekerkaMovingResidual
    rw [div_self hs.ne', one_pow, mul_one]
    ring
  · let s := R + t * a
    have hBase : HasDerivAt (mullinsSekerkaRadialField Δ Γ R)
        ((Δ - 2 * Γ / R) * R / s ^ 2) s := by
      have h := (((hasDerivAt_id' s).inv hs.ne').const_mul ((Δ - 2 * Γ / R) * R)).const_sub Δ
      apply (show HasDerivAt
        (mullinsSekerkaRadialField Δ Γ R) (-((Δ - 2 * Γ / R) * R * (-1 / s ^ 2))) s by
          simpa only [mullinsSekerkaRadialField, div_eq_mul_inv, Pi.inv_apply] using! h).congr_deriv
      ring
    have hMode := (mullinsSekerka_exterior_mode_deriv m s hs).const_mul
      (mullinsSekerkaMovingResidual Δ Γ R a b c cotθ t)
    change deriv ((mullinsSekerkaRadialField Δ Γ R) +
      fun y => mullinsSekerkaMovingResidual Δ Γ R a b c cotθ t * (s / y) ^ (m + 2)) s = _
    rw [(hBase.add hMode).deriv]
    ring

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
  let s := fun t : ℝ => R + t * a
  let p := fun t : ℝ => t * b
  let W := fun t : ℝ => Real.sqrt (s t ^ 2 + p t ^ 2)
  let Q := mullinsSekerkaMovingResidual Δ Γ R a b c cotθ
  let K := (Δ - 2 * Γ / R) * R
  have hs0 : s 0 = R := by simp [s]
  have hp0 : p 0 = 0 := by simp [p]
  have hW0 : W 0 = R := by simp [W, hs0, hp0, Real.sqrt_sq hR.le]
  have hs : HasDerivAt s a 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add R
  have hp : HasDerivAt p b 0 := by simpa [p] using (hasDerivAt_id' (0 : ℝ)).mul_const b
  have hW : HasDerivAt W a 0 := by
    have harg : HasDerivAt (fun t => s t ^ 2 + p t ^ 2) (2 * R * a) 0 := by
      apply ((hs.pow 2).add (hp.pow 2)).congr_deriv
      simp [hs0, hp0, mul_assoc, mul_left_comm, mul_comm]
    apply (harg.sqrt (by simp [hs0, hp0, hR.ne'])).congr_deriv
    change 2 * R * a / (2 * W 0) = _
    rw [hW0]
    field_simp [hR.ne']
  have hQ0 : Q 0 = 0 := by
    dsimp [Q, mullinsSekerkaMovingResidual, axisymmetricRadialCurvature, mullinsSekerkaRadialField]
    simp [Real.sqrt_sq hR.le]
    field_simp [hR.ne'] <;> ring
  have hQ : HasDerivAt Q
      (((m : ℝ) * ((m : ℝ) + 3) * Γ / R ^ 2 - mullinsSekerkaBaseGradient Δ Γ R) * a) 0 := by
    have hCurv := mullinsSekerka_axisymmetric_mode_curvature R a b c cotθ
      (((m : ℝ) + 1) * ((m : ℝ) + 2)) hR hMode
    have hBase := ((hs.inv (by simpa [hs0] using hR.ne')).const_mul K).const_sub Δ
    have hBase' : HasDerivAt (fun t => mullinsSekerkaRadialField Δ Γ R (s t))
        (mullinsSekerkaBaseGradient Δ Γ R * a) 0 := by
      apply (show HasDerivAt (fun t => mullinsSekerkaRadialField Δ Γ R (s t))
        (-(K * (-a / s 0 ^ 2))) 0 by
          simpa only [mullinsSekerkaRadialField, div_eq_mul_inv, K, Pi.inv_apply] using! hBase).congr_deriv
      rw [hs0]
      unfold mullinsSekerkaBaseGradient
      dsimp only [K]
      field_simp [hR.ne'] <;> ring
    apply ((hCurv.const_mul Γ).sub hBase').congr_deriv
    ring
  have hnR := hs.div hW (by simpa [hW0] using hR.ne')
  have hnT := hp.div hW (by simpa [hW0] using hR.ne')
  have hBaseFlux := (hasDerivAt_const (0 : ℝ) K).div (hs.pow 2) (by simp [hs0, hR.ne'])
  have hCorrection := ((hasDerivAt_const (0 : ℝ) ((m : ℝ) + 2)).div hs
    (by simpa [hs0] using hR.ne')).mul hQ
  have hVel := (((hnR.mul (hBaseFlux.sub hCorrection)).sub (hnT.mul hT.hasDerivAt)).const_mul M)
  apply hVel.congr_deriv
  simp only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,
    hs0, hp0, hW0, hQ0, hT0, mul_zero, zero_mul, zero_div, add_zero, sub_zero,
    mullinsSekerkaModeGrowth, mullinsSekerkaBaseGradient, K]
  field_simp [hR.ne'] <;> ring

/-- The quadrupole first makes the linearized normal velocity grow. -/
theorem mullinsSekerka_moving_quadrupole_threshold
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    (∃ m : ℕ, 0 < m ∧
      0 < deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0) ↔
      14 * Γ / Δ < R := by
  have h (m : ℕ) :
      deriv (mullinsSekerkaMovingVelocity m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 (fun _ => 0)) 0 =
        mullinsSekerkaModeGrowth m Δ Γ R M := by
    simpa only [one_mul] using
      (mullinsSekerka_moving_velocity_linearization m Δ Γ R M 1 0
        (-(((m : ℝ) + 1) * ((m : ℝ) + 2))) 0 hR (by simp)
        (fun _ => 0) (by fun_prop) rfl).deriv
  simpa only [h] using mullinsSekerka_shape_instability Δ Γ R M hΔ hΓ hR hM

end Coelestis.Microstructure
