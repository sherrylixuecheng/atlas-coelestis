import Coelestis.Spectroscopy.KramersKronigAnalytic

/-!
# Tests for the analytic Kramers–Kronig relations

A double pole in the lower half-plane provides a nonzero response satisfying
the analytic hypotheses. At observation frequency one its value is `i/2`.
-/

namespace Coelestis.Spectroscopy.Test

open Complex Filter Topology Set

private noncomputable def doublePole (z : ℂ) : ℂ := ((1 - z * I)⁻¹) ^ 2

private theorem doublePole_differentiable {z : ℂ} (hz : 0 ≤ z.im) :
    DifferentiableAt ℂ doublePole z := by
  have hn : (1 : ℂ) - z * I ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have h : DifferentiableAt ℂ (fun z : ℂ => 1 - z * I) z := by fun_prop
  exact (h.inv hn).pow 2

private theorem doublePole_decay :
    ∀ δ > 0, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.im → B ≤ ‖z‖ → ‖doublePole z‖ ≤ δ := by
  intro δ hδ
  refine ⟨2 + 1 / δ, fun z _ hz => ?_⟩
  have ht := norm_sub_le (1 : ℂ) (1 - z * I)
  rw [sub_sub_cancel, norm_mul, norm_I, mul_one, norm_one] at ht
  have hratio : 0 ≤ 1 / δ := by positivity
  have hOne : 1 ≤ ‖(1 : ℂ) - z * I‖ := by linarith
  have hD : 0 < ‖(1 : ℂ) - z * I‖ := zero_lt_one.trans_le hOne
  have hLarge : 1 / δ ≤ ‖(1 : ℂ) - z * I‖ :=
    by linarith
  have hLinear : 1 ≤ δ * ‖(1 : ℂ) - z * I‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).1 hLarge
  have hSquared : ‖(1 : ℂ) - z * I‖ ≤ δ * ‖(1 : ℂ) - z * I‖ ^ 2 := by
    simpa only [one_mul, pow_two, mul_assoc] using
      mul_le_mul_of_nonneg_right hLinear hD.le
  unfold doublePole
  rw [norm_pow, norm_inv, inv_pow, inv_eq_one_div]
  exact (div_le_iff₀ (by positivity)).2 (hOne.trans hSquared)

example :
    Tendsto (fun p : ℝ × ℝ => (dispersionCutoff (fun x => doublePole x) 1 p.1 p.2).im)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℝ => (dispersionCutoff (fun x => doublePole x) 1 p.1 p.2).re)
        (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (-Real.pi / 2)) := by
  have hre : (doublePole 1).re = 0 := by
    norm_num [doublePole, pow_two, Complex.mul_re, Complex.mul_im, Complex.inv_re,
      Complex.inv_im, Complex.normSq_apply]
  have him : (doublePole 1).im = 1 / 2 := by
    norm_num [doublePole, pow_two, Complex.mul_re, Complex.mul_im, Complex.inv_re,
      Complex.inv_im, Complex.normSq_apply]
  have h := analytic_kramersKronig_components doublePole 1
    (fun _ hz => (doublePole_differentiable hz).continuousAt.continuousWithinAt)
    (fun _ hz => (doublePole_differentiable hz.le).differentiableWithinAt)
    (doublePole_differentiable (by simp)) doublePole_decay
  simpa [hre, him, div_eq_mul_inv] using h

end Coelestis.Spectroscopy.Test
