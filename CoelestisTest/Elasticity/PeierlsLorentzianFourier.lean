import Coelestis.Elasticity.PeierlsLorentzianFourier

open Coelestis.Elasticity
open scoped FourierTransform


example (w : ℝ) (hw : 0 < w) : (𝓕 (pnLorentzianSlope w)) 0 = 1 := by
  rw [pn_lorentzian_fourier w hw]
  simp

/-- Known answer away from zero frequency: width `w = 2` at `t = 1` gives `exp(−4π)`. -/
example : (𝓕 (pnLorentzianSlope 2)) 1 = (Real.exp (-(4 * Real.pi)) : ℂ) := by
  rw [pn_lorentzian_fourier 2 (by norm_num)]
  simp only [abs_one, mul_one]
  ring_nf

/-- Reciprocal-lattice harmonic `n = 3` for `w = 1`, `b = 2`: `exp(−π)³`. -/
example : (𝓕 (pnLorentzianSlope 1)) ((3 : ℕ) / 2) = ((Real.exp (-Real.pi) ^ 3 : ℝ) : ℂ) := by
  rw [pn_lorentzian_reciprocal_harmonic 1 2 (by norm_num) (by norm_num) 3]
  ring_nf
