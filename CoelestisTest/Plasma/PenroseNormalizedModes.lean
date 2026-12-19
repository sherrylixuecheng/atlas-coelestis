import Coelestis.Plasma.PenroseNormalizedModes

/-! PL-13. A nonzero velocity-profile value and an integrable neutral threshold witness. -/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory

example : penroseModeProfile (fun _ => 2) Complex.I 1 = 1 + Complex.I := by
  rw [penroseModeProfile]
  have h : (1 : ℂ) - Complex.I ≠ 0 := by
    intro he
    have hm := congrArg Complex.im he
    norm_num at hm
  change (2 : ℂ) * (1 / (1 - Complex.I)) = 1 + Complex.I
  rw [← mul_div_assoc, mul_one]
  apply (div_eq_iff h).2
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

example : ¬ (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
    (∀ v : ℝ, ((v : ℂ) - z) * f v = 0) ∧ (∫ v, f v) = 1) := by
  have hg : Integrable (fun _ : ℝ => (0 : ℝ)) := integrable_zero _ _ _
  have hs : ∀ᵐ v : ℝ ∂volume, (0 : ℝ) * (v ^ 2 - 0 ^ 2) ≤ 0 := by simp
  have h := penrose_normalized_mode_threshold (fun _ => 0) hg
    (by intro v; rfl) 0 hs 1 (by norm_num)
  have hnot : ¬ (1 : ℝ) ^ 2 < ∫ _ : ℝ, (0 : ℝ) := by norm_num
  simpa using (not_congr h).2 hnot

end Coelestis.Plasma
