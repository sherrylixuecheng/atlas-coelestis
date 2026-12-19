import Coelestis.Plasma.LorentzianForcedResponse

open Coelestis.Plasma

example (a t : ℝ) : lorentzianSineKernel a 0 t = 0 := by
  simp [lorentzianSineKernel]

example (g : ℝ → ℂ) (hg : Continuous g) (a t : ℝ) (ht : 0 ≤ t) :
    g t = g t - (0 : ℂ) * ∫ s in (0 : ℝ)..t, lorentzianSineKernel a 0 (t-s) * g s := by
  simpa only [Complex.ofReal_zero] using
    lorentzian_forced_response g g a 0 hg hg (by intros; simp) t ht
