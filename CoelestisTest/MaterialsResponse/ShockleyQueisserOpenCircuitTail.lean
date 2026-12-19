import Coelestis.MaterialsResponse.ShockleyQueisserOpenCircuitTail

open Coelestis.MaterialsResponse MeasureTheory Set

example : Real.exp (-2) ≤ ∫ e in Ioi (1 : ℝ), planckPhotonSpectrum 1 e := by
  have h : -((1 : ℝ) + 1) / 1 = -2 := by norm_num
  rw [← h]
  exact planck_photon_spectrum_tail_lower (T := 1) (g := 1) (by norm_num) (by norm_num)
