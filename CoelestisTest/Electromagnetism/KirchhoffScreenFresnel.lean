import Coelestis.Electromagnetism.KirchhoffScreenFresnel

/-!
# Tests for EL-10 · From the Kirchhoff box integral to the Fresnel kernel

* Known answers: two points above one another on parallel planes are `|c - c'|` apart; the lifted
  screen point has height `c`; the Fresnel field of an empty aperture is zero; with a point-like
  aperture (`S = 0`) the Fresnel kernel bound reduces to the near-field term `1/z²`.
* Witness: the constant solution `u = c` of `Δu = 0` (`k = 0`) in the cube `[-1, 1]³`, the
  observation point `(0, 0, -1/2)` (height `z = 1/2` above the screen face `x₂ = -1`), the whole
  screen rectangle as aperture with unit incident data, and `S = 2` satisfy every hypothesis of
  `kirchhoff_box_fresnel_error` together.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffScreenFresnelTest

open MeasureTheory Set Coelestis.Electromagnetism

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example (c c' : ℝ) (r : ScreenPlane) : ‖screenPoint3 c r - screenPoint3 c' r‖ = |c - c'| := by
  rw [norm_screenPoint3_sub, sub_self, norm_zero]
  simp [Real.sqrt_sq_eq_abs]

example (c : ℝ) (r : ScreenPlane) : screenPoint3 c r 2 = c := by
  simp [screenPoint3]

example (k z : ℝ) (U : ScreenPlane → ℂ) (x : ScreenPlane) :
    kirchhoffFresnelField k z ∅ U x = 0 := by
  simp [kirchhoffFresnelField]

example (k z : ℝ) : kirchhoffFresnelBound k z 0 = 1 / z ^ 2 := by
  simp [kirchhoffFresnelBound]

theorem laplacian_const (c : ℂ) (x : E3) : kirchhoffLaplacian3 (fun _ => c) x = 0 := by
  simp [kirchhoffLaplacian3]

/-- The cube `[-1, 1]³`. -/
def lo : Fin 3 → ℝ := fun _ => -1
/-- The cube `[-1, 1]³`. -/
def hi : Fin 3 → ℝ := fun _ => 1

theorem aperture_radius :
    ∀ᵐ r ∂volume.restrict (screenRect lo hi), ‖(0 : ScreenPlane) - r‖ ^ 2 ≤ 2 := by
  refine (ae_restrict_iff' (measurableSet_screenRect lo hi)).2 (ae_of_all _ fun r hr => ?_)
  have h0 := hr.1 0
  have h0' := hr.2 0
  have h1 := hr.1 1
  have h1' := hr.2 1
  simp only [lo, hi, Function.comp_apply] at h0 h0' h1 h1'
  rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

theorem unit_integrableOn : IntegrableOn (fun _ : ScreenPlane => (1 : ℂ)) (screenRect lo hi) :=
  integrableOn_const (isCompact_screenRect lo hi).measure_lt_top.ne

/-- Witness: all hypotheses of `kirchhoff_box_fresnel_error` hold together for a constant
Helmholtz solution (`k = 0`) in the cube, unit incident data on the full screen rectangle. -/
theorem witness (c : ℂ) :
    ‖(fun _ : E3 => c) (screenPoint3 (lo 2 + 1 / 2) 0) -
        kirchhoffFresnelField 0 (1 / 2) (screenRect lo hi) (fun _ => 1) 0 -
        kirchhoffScreenRemainder 0 (fun _ => c) (screenPoint3 (lo 2 + 1 / 2) 0) lo hi‖ ≤
      1 / (4 * Real.pi) *
          ((|(0 : ℝ)| + 1 / (1 / 2)) * (1 / (1 / 2)) *
              (∫ r in screenRect lo hi,
                ‖(fun _ : E3 => c) (screenPoint3 (lo 2) r) -
                  (screenRect lo hi).indicator (fun _ => (1 : ℂ)) r‖) +
            1 / (1 / 2) * ∫ r in screenRect lo hi,
              ‖kirchhoffPartial3 (fun _ : E3 => c) 2 (screenPoint3 (lo 2) r) -
                (screenRect lo hi).indicator
                  (fun r => Complex.I * ((0 : ℝ) : ℂ) * (fun _ => (1 : ℂ)) r) r‖) +
        1 / (4 * Real.pi) * kirchhoffFresnelBound 0 (1 / 2) 2 *
          ∫ r in screenRect lo hi, ‖(fun _ : ScreenPlane => (1 : ℂ)) r‖ :=
  kirchhoff_box_fresnel_error 0 (1 / 2) 2 (by norm_num) (fun _ => c) 0 lo hi contDiff_const
    (by simp [lo, hi]) (by simp [lo, hi]) (by norm_num [lo, hi])
    (fun y _ => by simp [laplacian_const]) (screenRect lo hi) (measurableSet_screenRect lo hi)
    subset_rfl (fun _ => 1) unit_integrableOn aperture_radius

end Coelestis.Electromagnetism.KirchhoffScreenFresnelTest
