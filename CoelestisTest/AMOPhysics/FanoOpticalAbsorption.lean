import Coelestis.AMOPhysics.FanoOpticalAbsorption

open Coelestis.AMOPhysics Complex

example : -((((1 : ℂ) ^ 2 / I - 2).im)) = 1 := by
  norm_num [Complex.div_im]

example (Δ Γ d t : ℝ) (hΓ : 0 < Γ) (ht : t ≠ 0) :
    let w := -d / t
    let D : ℂ := ((w - Δ : ℝ) : ℂ) + (Γ : ℂ) * I;
    -(Complex.im ((((d + t * w : ℝ) : ℂ) ^ 2 / D) - ((2*d*t + t^2*w : ℝ) : ℂ))) /
      (t^2 * Γ) = 0 := by
  dsimp only
  have hz := fano_optical_normalization (-d / t) Δ Γ d t hΓ ht
  dsimp only at hz
  rw [hz]
  rw [show (d / t + Δ) / Γ + (-d / t - Δ) / Γ = 0 by ring]
  simp
