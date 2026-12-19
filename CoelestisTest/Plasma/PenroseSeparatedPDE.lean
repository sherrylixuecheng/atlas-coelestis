import Coelestis.Plasma.PenroseSeparatedPDE

/-! PL-13 · The separated wave has unit normalization and a genuine growing time phase. -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Plasma

example (k : ℝ) (z : ℂ) : penrosePlaneWave k z 0 0 = 1 := by
  simp [penrosePlaneWave]

example : ‖penrosePlaneWave 1 Complex.I 1 0‖ = Real.exp 1 := by
  norm_num [penrosePlaneWave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

example :
    ¬ (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave 1 z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave 1 z t y * f v) x = 0) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave 1 z t)) x =
          ∫ v, penrosePlaneWave 1 z t x * f v)) := by
  have hsgn : ∀ᵐ v : ℝ ∂volume, (0 : ℝ) * (v ^ 2 - 0 ^ 2) ≤ 0 := by simp
  have h := penrose_separated_pde_threshold (fun _ => 0) (integrable_zero _ _ _)
    (by intro v; rfl) 0 hsgn 1 one_pos
  simpa using mt h.mp (by simp : ¬ (1 : ℝ) ^ 2 < ∫ _ : ℝ, (0 : ℝ))

end Coelestis.Plasma
