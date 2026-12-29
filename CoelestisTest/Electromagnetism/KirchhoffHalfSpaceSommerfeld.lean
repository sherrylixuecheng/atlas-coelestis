import Coelestis.Electromagnetism.KirchhoffHalfSpaceSommerfeld

/-!
# Tests for EL-10 · The five far faces of the Kirchhoff box vanish under the Sommerfeld condition

* Known answers: the corners of the half-space box; `|G(y)| = 1/(4π|y|)` at `|y| = 2`.
* Witness: a smoothed outgoing point source at the origin, `u = (1 - χ) G` with `k = 1` and a
  bump `χ` equal to `1` on the ball of radius `1/4` and `0` outside radius `1/2`, is `C²` on
  `ℝ³`, equals `G` in the half-space `x₂ ≥ 1` above the screen, solves the Helmholtz equation
  there, decays like `1/|x|` and satisfies the gradient Sommerfeld condition
  (`∂ᵢG - i x̂ᵢ G = -G x̂ᵢ/|x|`). So every hypothesis of `kirchhoff_halfspace_screen_tendsto`
  holds together, and its conclusion gives the limit of the screen integrals.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.KirchhoffHalfSpaceSommerfeldTest

open MeasureTheory Filter Set Coelestis.Electromagnetism
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

example : halfSpaceBoxLower 1 3 = ![-3, -3, 1] := rfl

example : halfSpaceBoxUpper 3 2 = 3 := rfl

example (y : E3) (hy : ‖y‖ = 2) : ‖kirchhoffGreen3 5 y‖ = 1 / (8 * Real.pi) := by
  rw [norm_kirchhoffGreen3, hy]; ring

/-- The bump: `1` on the ball of radius `1/4`, `0` outside radius `1/2`. -/
noncomputable def bump : ContDiffBump (0 : E3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smoothed outgoing point source at the origin, wavenumber `1`. -/
noncomputable def source (y : E3) : ℂ := (1 - ((bump y : ℝ) : ℂ)) * kirchhoffGreen3 1 y

theorem one_le_norm_of_half (y : E3) (hy : 1 ≤ y 2) : 1 ≤ ‖y‖ := by
  have h := PiLp.norm_apply_le y 2
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self (y 2)]

theorem source_eventuallyEq (y : E3) (hy : 1 / 2 < ‖y‖) :
    source =ᶠ[𝓝 y] kirchhoffGreen3 1 := by
  have hopen : IsOpen {y' : E3 | 1 / 2 < ‖y'‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hy] with y' hy'
  have h0 : bump y' = 0 := bump.zero_of_le_dist (by
    rw [dist_zero_right]; exact le_of_lt hy')
  simp [source, h0]

theorem source_eq (y : E3) (hy : 1 / 2 < ‖y‖) : source y = kirchhoffGreen3 1 y :=
  (source_eventuallyEq y hy).eq_of_nhds

theorem contDiff_source : ContDiff ℝ 2 source := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hev : source =ᶠ[𝓝 (0 : E3)] fun _ => (0 : ℂ) := by
      filter_upwards [bump.eventuallyEq_one] with y' hy'
      simp [source, hy']
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hb : ContDiff ℝ 2 (fun y : E3 => ((bump y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := 2))
    exact (contDiffAt_const.sub hb.contDiffAt).mul (contDiffAt_kirchhoffGreen3 1 hy)

theorem source_helmholtz (y : E3) (hy : 1 ≤ y 2) :
    kirchhoffLaplacian3 source y + ((1 : ℝ) : ℂ) ^ 2 * source y = 0 := by
  have hn := one_le_norm_of_half y hy
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hn; linarith
  rw [kirchhoffLaplacian3_congr (source_eventuallyEq y (by linarith)), source_eq y (by linarith)]
  have h := kirchhoffGreen3_shift_helmholtz 1 0 y (by simpa using hy0)
  simpa using h

theorem source_decay : ∃ M R₀ : ℝ, ∀ y : E3, 1 ≤ y 2 → R₀ ≤ ‖y‖ →
    ‖source y‖ ≤ M / ‖y‖ := by
  refine ⟨1, 0, fun y hy _ => ?_⟩
  have hn := one_le_norm_of_half y hy
  rw [source_eq y (by linarith), norm_kirchhoffGreen3]
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith [Real.pi_gt_three]

theorem source_sommerfeld : ∀ ε > 0, ∃ R : ℝ, ∀ y : E3, 1 ≤ y 2 → R ≤ ‖y‖ → ∀ i : Fin 3,
    ‖kirchhoffPartial3 source i y - ((1 : ℝ) : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) * source y‖ ≤
      ε / ‖y‖ := by
  intro ε hε
  refine ⟨1 / ε, fun y hy hR i => ?_⟩
  have hn := one_le_norm_of_half y hy
  have hpos : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hpos
  have hG : (kirchhoffGreen3 1 : E3 → ℂ) = fun y' => kirchhoffGreen3 1 (y' - 0) := by
    funext y'; simp
  rw [kirchhoffPartial3_congr i (source_eventuallyEq y (by linarith)), source_eq y (by linarith),
    hG, kirchhoffPartial3_green_shift 1 0 y (by simpa using hy0) i]
  simp only [sub_zero]
  have hyC : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hexpr : (((1 : ℝ) : ℂ) * Complex.I - 1 / ((‖y‖ : ℝ) : ℂ)) * kirchhoffGreen3 1 y *
        ((y i / ‖y‖ : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * Complex.I * ((y i / ‖y‖ : ℝ) : ℂ) *
          kirchhoffGreen3 1 y =
      -(kirchhoffGreen3 1 y * ((y i / ‖y‖ / ‖y‖ : ℝ) : ℂ)) := by
    push_cast; field_simp; ring
  rw [hexpr, norm_neg, norm_mul, norm_kirchhoffGreen3, Complex.norm_real, Real.norm_eq_abs]
  have hc : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have hq : |y i / ‖y‖ / ‖y‖| ≤ 1 / ‖y‖ := by
    have h1 : |y i / ‖y‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hc
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right h1 hpos.le
  have hε' : 1 / ‖y‖ ≤ ε := by
    rw [div_le_iff₀ hpos]; rw [div_le_iff₀ hε] at hR; linarith
  calc 1 / (4 * Real.pi * ‖y‖) * |y i / ‖y‖ / ‖y‖| ≤ 1 / ‖y‖ * (1 / ‖y‖) := by
        gcongr
        · nlinarith [Real.pi_gt_three]
    _ ≤ ε / ‖y‖ := by
        rw [show ε / ‖y‖ = ε * (1 / ‖y‖) by ring]
        gcongr

/-- All hypotheses of the half-space theorem hold together for the smoothed point source; the
screen integrals over `[-L, L]²` at height `1` converge to the field at `(0, 0, 2)`. -/
example : Tendsto (fun L : ℝ =>
      kirchhoffField 1 1 (screenRect (halfSpaceBoxLower 1 L) (halfSpaceBoxUpper L))
        (fun r => source (screenPoint3 1 r))
        (fun r => kirchhoffPartial3 source 2 (screenPoint3 1 r)) 0)
      atTop (𝓝 (source (screenPoint3 (1 + 1) 0))) :=
  kirchhoff_halfspace_screen_tendsto 1 1 1 one_pos source 0 contDiff_source source_helmholtz
    source_decay source_sommerfeld

end Coelestis.Electromagnetism.KirchhoffHalfSpaceSommerfeldTest
