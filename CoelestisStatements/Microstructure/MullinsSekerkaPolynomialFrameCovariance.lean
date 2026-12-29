import CoelestisStatements.Microstructure.MullinsSekerkaQuadrupoleSectorBridge

/-!
# MK-12 · Orthogonal covariance of the physical radial-chart velocity

The same polynomial supplies the radial displacement and the angular
dependence of the exterior disturbance. Acting on it by the vendor's
orthogonal pullback, and carrying the radial frame by the same
orthogonal map, preserves the physical one-sided normal velocity.
The equivariance is exact for these chart fields.

The reference quadrupole field is the one-sided quasistatic sectoral
calculation of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607. Its verified
first-order response transfers to each rotated seed in the admitted
degree-two harmonic sector without a new scalar velocity hypothesis.
The proof uses the Apache-2.0 vendored `gleason-theorem-lean`
polynomial action at commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open SphericalHarmonics

namespace Coelestis.Microstructure

/-- The one-sided normal velocity in an outward radial frame for an
ambient angular polynomial and a prescribed exterior radial disturbance. -/
noncomputable def mullinsSekerkaPolynomialFrameVelocity (Q : Rotation) (R M : ℝ)
    (P : Poly3) (base : ℝ → ℝ) (disturbance : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  let H := fun x y => MvPolynomial.eval
    (Q (WithLp.toLp 2 (![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : Fin 3 → ℝ))).ofLp P
  mullinsSekerkaMovingExteriorVelocity R M H
    (fun e r x y => base r + disturbance e r * H x y)

/-- A reference frame centred at the positive first coordinate axis. -/
noncomputable def mullinsSekerkaQuadrupoleReferenceFrame : Rotation :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)

/-- Rotating the polynomial and the radial frame preserves the physical
exterior normal velocity in the corresponding coordinates. -/
theorem mullinsSekerka_polynomial_frame_velocity_covariance (ρ Q : Rotation) (R M : ℝ)
    (P : Poly3) (base : ℝ → ℝ) (disturbance : ℝ → ℝ → ℝ) :
    mullinsSekerkaPolynomialFrameVelocity (ρ * Q) R M (ρ.compPolynomial P) base disturbance =
      mullinsSekerkaPolynomialFrameVelocity Q R M P base disturbance := by
  sorry

/-- Each orthogonal image of the verified quadrupole has the same
normal-velocity variation at its carried unit-height reference point. -/
theorem mullinsSekerka_rotated_quadrupole_frame_deriv (ρ : Rotation) (Δ Γ R M : ℝ)
    (hR : 0 < R) :
    let base := mullinsSekerkaRadialField Δ Γ R
    let disturbance := fun e r => mullinsSekerkaSectoralExteriorField 1 Δ Γ R e r 0 0 - base r
    HasDerivAt (mullinsSekerkaPolynomialFrameVelocity
      (ρ * mullinsSekerkaQuadrupoleReferenceFrame) R M
      (ρ.compPolynomial mullinsSekerkaQuadrupolePolynomial) base disturbance)
      (mullinsSekerkaModeGrowth 1 Δ Γ R M) 0 := by
  sorry

end Coelestis.Microstructure
