import Mathlib
import Coelestis.Spectroscopy.FermiGoldenRule

/-!
# EL-44 · Long-track angular phase matching

For a track of duration 2T, EL-55 gives the squared normalized amplitude
sinc²((ω − k u)T), where u = cos θ and k is wave number times speed.
With λ = kT, p = ω/k, the even kernel is sinc²((u−p)λ).
Reuse SP-05's exact mass π. Dilation and dominated convergence give a
unit point mass, including the threshold where the transverse weight
vanishes. The Maxwell radiation prefactor is not assumed to follow from this.
-/

set_option autoImplicit false
open MeasureTheory Filter Real Coelestis.Spectroscopy
open scoped Topology
namespace Coelestis.Electromagnetism

/-- Weak convergence tested against a bounded continuous angular weight. -/
theorem cherenkov_long_track (p : ℝ) (w : ℝ → ℝ) (hw : Continuous w)
    {M : ℝ} (hm : ∀ u, |w u| ≤ M) :
    Tendsto (fun L : ℝ => L / π * ∫ u : ℝ, sinc ((u - p) * L) ^ 2 * w u)
      atTop (𝓝 (w p)) := by
  let F := fun L x : ℝ => sinc x ^ 2 * w (x / L + p)
  have h : Tendsto (fun L => ∫ x, F L x) atTop (𝓝 (∫ x : ℝ, sinc x ^ 2 * w p)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => sinc x ^ 2 * M) ?_ ?_ (integrable_sinc_sq.mul_const M) ?_
    · filter_upwards with L
      exact ((continuous_sinc.pow 2).mul (hw.comp
        ((continuous_id.div_const L).add continuous_const))).aestronglyMeasurable
    · filter_upwards with L
      filter_upwards with x
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (sinc x))]
      exact mul_le_mul_of_nonneg_left (hm _) (sq_nonneg _)
    · filter_upwards with x
      have hx : Tendsto (fun L : ℝ => x / L) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hxp := hx.add_const p
      rw [zero_add] at hxp
      exact tendsto_const_nhds.mul ((hw.tendsto p).comp hxp)
  rw [integral_mul_const, integral_sinc_sq] at h
  have h' := h.div_const π
  rw [mul_div_cancel_left₀ _ pi_ne_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have he : (∫ u : ℝ, sinc ((u - p) * L) ^ 2 * w u) =
      L⁻¹ * ∫ x, F L x := by
    have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun u : ℝ => sinc ((u - p) * L) ^ 2 * w u) p
    have hscale := Measure.integral_comp_mul_right (F L) L
    rw [abs_of_pos (inv_pos.mpr hL), smul_eq_mul] at hscale
    rw [← hshift, ← hscale]
    simp [F, hL.ne']
  rw [he]
  field_simp [hL.ne', pi_ne_zero]

/-- The angular interval is encoded by extending 1−u² by zero. At or
below threshold (p ≥ 1) the limit is zero, without an endpoint mass term. -/
theorem cherenkov_transverse_limit (p : ℝ) :
    Tendsto (fun L : ℝ => L / π * ∫ u : ℝ, sinc ((u - p) * L) ^ 2 * max 0 (1 - u ^ 2))
      atTop (𝓝 (max 0 (1 - p ^ 2))) := by
  apply cherenkov_long_track p (fun u => max 0 (1 - u ^ 2)) (by fun_prop) (M := 1)
  intro u
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (sq_nonneg _))

end Coelestis.Electromagnetism
