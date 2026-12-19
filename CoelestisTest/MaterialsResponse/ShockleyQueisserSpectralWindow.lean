import Coelestis.MaterialsResponse.ShockleyQueisserSpectralWindow

open Coelestis.MaterialsResponse Set

example : spectralWindowEfficiency 2 1 4 1 1 1 (2, 0) = 0 := by
  simp [spectralWindowEfficiency]

example : ∃ x ∈ Icc (1 : ℝ) 3 ×ˢ Icc (0 : ℝ) 2,
    IsMaxOn (spectralWindowEfficiency 2 1 4 1 1 1) (Icc 1 3 ×ˢ Icc 0 2) x :=
  radiative_spectral_window_optimum 2 1 4 1 1 1 1 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
