import Coelestis.Electromagnetism.CherenkovFiniteTrack

open Coelestis.Electromagnetism

-- At zero detuning the phases add coherently over the whole interval.
example : cherenkovTrackAmplitude 1 0 = 2 := by
  simpa using cherenkov_track_amplitude 1 0

-- On the cone the normalized kernel reduces to its polarization factor.
example : (1 - (1/2 : ℝ)^2) * ‖cherenkovTrackAmplitude 1 (1 - 2 * 1 * (1/2)) / 2‖ ^ 2 =
    3 / 4 := by
  norm_num [cherenkov_track_amplitude]
