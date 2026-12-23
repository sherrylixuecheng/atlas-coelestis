import Coelestis.SolidElectronic.WannierFourierApproximation

/-! # BS-15 · Angular Fourier lift of the constant mode -/

open Coelestis.SolidElectronic

example (z : Fin 2 → ℂ) :
    wannierEntireFourier (Finsupp.single (0 : Fin 2 → ℤ) 1) z = 1 := by
  classical
  simp [wannierEntireFourier, Finsupp.support_single _ one_ne_zero]
