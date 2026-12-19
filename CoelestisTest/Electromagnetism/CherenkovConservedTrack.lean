import Coelestis.Electromagnetism.CherenkovConservedTrack

/-! EL-45 · The axial coordinate detects a nonzero endpoint defect. -/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

example :
    (∫ t in (-1 : ℝ)..1, fderiv ℝ (fun p : ℝ × ℝ => p.2) (t, 2 * t) (1, 2)) = 4 := by
  have h := cherenkov_moving_track_endpoint_terms (fun p : ℝ × ℝ => p.2)
    contDiff_snd 1 2 1
  norm_num at h
  exact h

example : (0 : ℂ) * cherenkovTrackAmplitude 1 0 = 0 := by
  simp

end Coelestis.Electromagnetism
