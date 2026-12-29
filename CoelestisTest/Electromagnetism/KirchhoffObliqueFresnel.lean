import Coelestis.Electromagnetism.KirchhoffObliqueFresnel

/-!
# Tests for EL-10 · Fresnel limit of the Kirchhoff integral at oblique incidence

* Known answers: the plane wave is `1` at the origin; for the direction `d = (3/5, 0, 4/5)` its
  `x₂`-derivative is `(4/5) ik` times the wave; at `γ = 1` the oblique theorem gives EL-63's
  normal-incidence bound exactly (inclination factor `1`).
* Witness: `k = 1`, `z = 1`, the oblique unit direction `d = (3/5, 0, 4/5)`, the unit disc as
  aperture about `x = 0` and `S = 1` satisfy every hypothesis of
  `kirchhoffField_fresnel_error_planeWave` together.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffObliqueFresnelTest

open MeasureTheory Set Coelestis.Electromagnetism

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example (k : ℝ) (d : Fin 3 → ℝ) : planeWave3 k d 0 = 1 := by
  simp [planeWave3, diffractionPhase]

/-- The oblique direction `(3/5, 0, 4/5)`, angle of incidence `cos θ = 4/5`. -/
private noncomputable def dObl : Fin 3 → ℝ := ![3 / 5, 0, 4 / 5]

private theorem dObl_unit : dObl 0 ^ 2 + dObl 1 ^ 2 + dObl 2 ^ 2 = 1 := by
  norm_num [dObl]

example (k : ℝ) (y : E3) :
    kirchhoffPartial3 (planeWave3 k dObl) 2 y =
      Complex.I * k * (4 / 5 : ℝ) * planeWave3 k dObl y := by
  rw [kirchhoffPartial3_planeWave3]
  simp [dObl]

/-- At normal incidence (`γ = 1`) the oblique theorem is EL-63's `kirchhoffField_fresnel_error`. -/
example (k z S : ℝ) (hz : 0 < z) (A : Set ScreenPlane) (U : ScreenPlane → ℂ) (x : ScreenPlane)
    (hU : IntegrableOn U A) (hAperture : ∀ᵐ r ∂volume.restrict A, ‖x - r‖ ^ 2 ≤ S) :
    ‖kirchhoffField k z A U (fun r => Complex.I * k * U r) x - kirchhoffFresnelField k z A U x‖ ≤
      1 / (4 * Real.pi) * kirchhoffFresnelBound k z S * ∫ r in A, ‖U r‖ := by
  have h := kirchhoffField_fresnel_error_oblique k z S 1 hz (by norm_num) A U x hU hAperture
  simpa only [Complex.ofReal_one, mul_one, show ((1 + 1) / 2 : ℝ) = 1 by norm_num, one_mul] using h

private theorem disc_aperture :
    ∀ᵐ r ∂volume.restrict (Metric.closedBall (0 : ScreenPlane) 1),
      ‖(0 : ScreenPlane) - r‖ ^ 2 ≤ 1 := by
  refine (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2
    (ae_of_all _ fun r hr => ?_)
  rw [Metric.mem_closedBall, dist_zero_right] at hr
  rw [zero_sub, norm_neg]
  nlinarith [norm_nonneg r]

/-- Witness: all hypotheses of `kirchhoffField_fresnel_error_planeWave` hold together for an
obliquely incident unit plane wave on the unit disc. -/
private theorem witness :
    ‖kirchhoffField 1 1 (Metric.closedBall 0 1)
          (fun r => planeWave3 1 dObl (screenPoint3 0 r))
          (fun r => kirchhoffPartial3 (planeWave3 1 dObl) 2 (screenPoint3 0 r)) 0 -
        (((1 + dObl 2) / 2 : ℝ) : ℂ) *
          kirchhoffFresnelField 1 1 (Metric.closedBall 0 1)
            (fun r => planeWave3 1 dObl (screenPoint3 0 r)) 0‖ ≤
      1 / (4 * Real.pi) * kirchhoffFresnelBound 1 1 1 *
        volume.real (Metric.closedBall (0 : ScreenPlane) 1) :=
  kirchhoffField_fresnel_error_planeWave 1 1 1 0 one_pos dObl dObl_unit _
    measure_closedBall_lt_top.ne 0 disc_aperture

end Coelestis.Electromagnetism.KirchhoffObliqueFresnelTest
