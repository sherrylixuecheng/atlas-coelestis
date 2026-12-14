import Coelestis.AMOPhysics.WeisskopfWigner

/-!
# Tests for AM-07 · Weisskopf–Wigner decay and natural linewidth

Use `c(t) = exp(-t - 3it)` so that the model holds with nonzero carrier frequency `3` and
positive population decay rate `2`. Check the signed Fourier amplitude above resonance,
the peak and both half-height points, and the mean lifetime.
-/

namespace Coelestis.AMOPhysics.Test

open Complex MeasureTheory Set

private noncomputable def decay (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) - 3 * t * I)

private theorem decay_model (t : ℝ) (_ht : 0 ≤ t) :
    decay t = Complex.exp (-(2 : ℂ) / 2 * t - (3 : ℂ) * t * I) := by
  unfold decay
  congr 1
  ring

example : decay 0 = 1 := by
  simp [decay]

example : IntegrableOn (fun t : ℝ => decay t * Complex.exp (4 * t * I)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), decay t * Complex.exp (4 * t * I)) = (1 + I) / 2 := by
  have h := weisskopfWigner_transform decay 2 3 4 (by norm_num) decay_model
  norm_num only [Complex.ofReal_ofNat] at h
  refine ⟨h.1, ?_⟩
  rw [h.2, one_mul]
  apply (div_eq_iff ?_).mpr
  · calc
      (1 : ℂ) = (1 - I ^ 2) / 2 := by rw [Complex.I_sq]; norm_num
      _ = ((1 + I) / 2) * (1 - I) := by ring
  · intro hzero
    have hre := congrArg Complex.re hzero
    norm_num at hre

example : weisskopfWignerSpectrum decay 3 = 1 := by
  rw [weisskopfWignerSpectrum_eq decay 2 3 3 (by norm_num) decay_model]
  norm_num

example : weisskopfWignerSpectrum decay 2 = 1 / 2 ∧ weisskopfWignerSpectrum decay 4 = 1 / 2 := by
  rw [weisskopfWignerSpectrum_eq decay 2 3 2 (by norm_num) decay_model,
    weisskopfWignerSpectrum_eq decay 2 3 4 (by norm_num) decay_model]
  norm_num

example : (∫ t in Ioi (0 : ℝ), ‖decay t‖ ^ 2) = 1 / 2 :=
  weisskopfWigner_mean_lifetime decay 2 3 (by norm_num) decay_model

end Coelestis.AMOPhysics.Test
