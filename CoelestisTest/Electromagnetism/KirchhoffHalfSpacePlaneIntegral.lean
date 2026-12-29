import Coelestis.Electromagnetism.KirchhoffHalfSpacePlaneIntegral
import CoelestisTest.Electromagnetism.KirchhoffHalfSpaceSommerfeld

/-!
# Tests for EL-10 · Kirchhoff's half-space integral: vanishing fields and the whole screen

* Known answers: rectangle membership of `(3, -2)` in `[-3, 3]²` and non-membership in `[-2.5, 2.5]²`;
  the screen point `(r, c)` has height `c`.
* Witness: the smoothed outgoing point source `source = (1 - χ) G` of the
  `KirchhoffHalfSpaceSommerfeld` tests (`k = 1`, screen `x₂ = 1`). It vanishes at infinity, and on
  the screen plane its normal derivative satisfies the quantitative rate
  `|∂₂G - i x̂₂ G| = |G x̂₂/|x|| ≤ 1/|x|²`. So every hypothesis of
  `kirchhoff_halfspace_screen_tendsto_of_vanishing` and of
  `kirchhoff_halfspace_plane_integral_of_rate` holds together, and the field at `(0, 0, 2)` is the
  Kirchhoff integral over the whole screen plane.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffHalfSpacePlaneIntegralTest

open MeasureTheory Filter Set Coelestis.Electromagnetism
  Coelestis.Electromagnetism.KirchhoffHalfSpaceSommerfeldTest
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example : (WithLp.toLp 2 ![3, -2] : ScreenPlane) ∈
    screenRect (halfSpaceBoxLower 1 3) (halfSpaceBoxUpper 3) := by
  rw [mem_screenRect_halfSpaceBox]; norm_num

example : (WithLp.toLp 2 ![3, -2] : ScreenPlane) ∉
    screenRect (halfSpaceBoxLower 1 (5 / 2)) (halfSpaceBoxUpper (5 / 2)) := by
  rw [mem_screenRect_halfSpaceBox]; norm_num

example (r : ScreenPlane) : screenPoint3 7 r 2 = 7 := by simp [screenPoint3]

theorem source_vanish : ∀ δ > 0, ∃ R : ℝ, ∀ y : E3, 1 ≤ y 2 → R ≤ ‖y‖ → ‖source y‖ ≤ δ :=
  halfSpace_vanishing_of_decay 1 source source_decay

/-- Quantitative Sommerfeld rate of the smoothed source on the screen plane `x₂ = 1`. -/
theorem source_rate : ∃ C R₀ : ℝ, ∀ r : ScreenPlane, R₀ ≤ ‖r‖ →
    ‖kirchhoffPartial3 source 2 (screenPoint3 1 r) - ((1 : ℝ) : ℂ) * Complex.I *
        ((screenPoint3 1 r 2 / ‖screenPoint3 1 r‖ : ℝ) : ℂ) * source (screenPoint3 1 r)‖ ≤
      C / ‖screenPoint3 1 r‖ ^ 2 := by
  refine ⟨1, 0, fun r _ => ?_⟩
  set y := screenPoint3 1 r
  have hy : 1 ≤ y 2 := by simp [y, screenPoint3]
  have hn := one_le_norm_of_half y hy
  have hpos : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hpos
  have hG : (kirchhoffGreen3 1 : E3 → ℂ) = fun y' => kirchhoffGreen3 1 (y' - 0) := by
    funext y'; simp
  rw [kirchhoffPartial3_congr 2 (source_eventuallyEq y (by linarith)), source_eq y (by linarith),
    hG, kirchhoffPartial3_green_shift 1 0 y (by simpa using hy0) 2]
  simp only [sub_zero]
  have hyC : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hexpr : (((1 : ℝ) : ℂ) * Complex.I - 1 / ((‖y‖ : ℝ) : ℂ)) * kirchhoffGreen3 1 y *
        ((y 2 / ‖y‖ : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I * ((y 2 / ‖y‖ : ℝ) : ℂ) *
          kirchhoffGreen3 1 y =
      -(kirchhoffGreen3 1 y * ((y 2 / ‖y‖ / ‖y‖ : ℝ) : ℂ)) := by
    push_cast; field_simp; ring
  rw [hexpr, norm_neg, norm_mul, norm_kirchhoffGreen3, Complex.norm_real, Real.norm_eq_abs]
  have hc : |y 2| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 2
  have hq : |y 2 / ‖y‖ / ‖y‖| ≤ 1 / ‖y‖ := by
    have h1 : |y 2 / ‖y‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hc
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h1 hpos.le
  calc 1 / (4 * Real.pi * ‖y‖) * |y 2 / ‖y‖ / ‖y‖| ≤ 1 / ‖y‖ * (1 / ‖y‖) := by
        gcongr
        · nlinarith [Real.pi_gt_three]
    _ = 1 / ‖y‖ ^ 2 := by ring

/-- The weakened half-space theorem applies to the smoothed source. -/
example : Tendsto (fun L : ℝ =>
      kirchhoffField 1 1 (screenRect (halfSpaceBoxLower 1 L) (halfSpaceBoxUpper L))
        (fun r => source (screenPoint3 1 r))
        (fun r => kirchhoffPartial3 source 2 (screenPoint3 1 r)) 0)
      atTop (𝓝 (source (screenPoint3 (1 + 1) 0))) :=
  kirchhoff_halfspace_screen_tendsto_of_vanishing 1 1 1 one_pos source 0 contDiff_source
    source_helmholtz source_vanish source_sommerfeld

/-- All hypotheses of the whole-plane theorem hold together for the smoothed source: the field
at `(0, 0, 2)` is the Kirchhoff integral over the whole screen plane `x₂ = 1`. -/
example : source (screenPoint3 (1 + 1) 0) =
    kirchhoffField 1 1 univ (fun r => source (screenPoint3 1 r))
      (fun r => kirchhoffPartial3 source 2 (screenPoint3 1 r)) 0 :=
  kirchhoff_halfspace_plane_integral_of_rate 1 1 1 one_pos source 0 contDiff_source
    source_helmholtz source_decay source_sommerfeld source_rate

end Coelestis.Electromagnetism.KirchhoffHalfSpacePlaneIntegralTest
