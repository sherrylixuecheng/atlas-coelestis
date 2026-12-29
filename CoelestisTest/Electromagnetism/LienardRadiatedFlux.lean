import CoelestisStatements.Electromagnetism.LienardRadiatedFlux
import Mathlib.Tactic

/-!
# EL-79 moving transverse-acceleration fixture

With unit charge, permittivity and light speed, speed (1/4) and orthogonal
acceleration of size (1/4), the exact integral of the emitted angular power is
(8/(675π)).
-/

set_option autoImplicit false

open Filter MeasureTheory Metric
open scoped InnerProductSpace Matrix Topology

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

private noncomputable def v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 / 4)
private noncomputable def a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 / 4)

example :
    (∫ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, lienardEmittedAngularFlux 1 1 1 n.val v a
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      8 / (675 * Real.pi) := by
  have hv : ‖v‖ = (1 / 4 : ℝ) := by norm_num [v, PiLp.norm_single, Real.norm_eq_abs]
  have ha : ‖a‖ = (1 / 4 : ℝ) := by norm_num [a, PiLp.norm_single, Real.norm_eq_abs]
  have hva : ⟪v, a⟫_ℝ = 0 := by
    norm_num [v, a, EuclideanSpace.inner_single_left]
  have hCross : ‖(WithLp.toLp 2 (v.ofLp ⨯₃ a.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      (1 / 256 : ℝ) := by
    rw [norm_cross_sq, hv, ha, hva]
    norm_num
  rw [lienard_emission_solid_angle 1 (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) v a (by rw [hv]; norm_num), lienardPower, ha, hCross]
  have hGamma : lienardGamma 1 v ^ 6 = (4096 / 3375 : ℝ) := by
    have hSquare : lienardGamma 1 v ^ 2 * (1 - ‖v‖ ^ 2 / (1 : ℝ) ^ 2) = 1 :=
      lienardGamma_sq_mul (by norm_num) (by rw [hv]; norm_num)
    have hz : lienardGamma 1 v ^ 2 = (16 / 15 : ℝ) := by
      rw [hv] at hSquare
      norm_num at hSquare
      linarith
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hz]
    norm_num
  rw [hGamma]
  field_simp [Real.pi_ne_zero] <;> ring


/-- The full retarded-trajectory contract applies at a stationary charge. The
Coulomb field may be nonzero, while the radius-scaled radiative flux tends to zero. -/
example (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Tendsto (fun R : ℝ => R ^ 2 *
      ⟪poyntingVector 1 1
        (lwElectricField (fun _ => 0) (R • n.val) 1 1 1 R)
        (lwMagneticField (fun _ => 0) (R • n.val) 1 1 1 R), n.val⟫_ℝ)
      atTop (𝓝 (0 : ℝ)) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ => 0
  have hz : LipschitzWith 0 z := LipschitzWith.const 0
  have hd : Differentiable ℝ z := differentiable_const _
  have hDeriv : deriv z = fun _ => 0 := deriv_const' (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3))
  have hAccel : deriv (deriv z) = fun _ => 0 := by rw [hDeriv]; exact deriv_const' _
  have hd2 : DifferentiableAt ℝ (deriv z) 0 := by rw [hDeriv]; exact differentiableAt_const _
  have h := lienard_power_from_retarded_flux z 0 1 (c := 1) (ε₀ := 1) (k := 0)
    (by norm_num) (by norm_num) (by norm_num) hz hd hd2
  have hCrossZero (u : EuclideanSpace ℝ (Fin 3)) : lwCross u 0 = 0 := by
    change WithLp.toLp 2 (crossProduct u.ofLp 0) = 0
    rw [map_zero]
    rfl
  have hFlux := (h.1 n).1
  dsimp only at hFlux
  rw [hAccel, hDeriv] at hFlux
  simpa [z, lienardAngularKappa, lienardEmittedAngularFlux, hCrossZero] using hFlux

end CoelestisTest.Electromagnetism
