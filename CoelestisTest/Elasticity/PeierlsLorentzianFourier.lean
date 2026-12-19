import Coelestis.Elasticity.PeierlsLorentzianFourier

open Coelestis.Elasticity
open scoped FourierTransform


example (w : ℝ) (hw : 0 < w) : (𝓕 (pnLorentzianSlope w)) 0 = 1 := by
  rw [pn_lorentzian_fourier w hw]
  simp
