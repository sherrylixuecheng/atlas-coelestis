import Coelestis.Electromagnetism.FrankTammRadiationFlux

/-! The radiation-zone spectrum vanishes on the forward axis, where the
transverse-current weight is zero. -/

set_option autoImplicit false

namespace CoelestisTest.Electromagnetism

open Coelestis.Electromagnetism

example (q κ v T : ℝ) : cherenkovPoyntingSpectrum q 1 1 κ v T 1 = 0 := by
  rw [cherenkov_poynting_spectrum_eq _ _ _ _ _ _ _ one_ne_zero one_ne_zero]
  norm_num

/-- Off-axis known answer on the Cherenkov cone: `q = μ = ω = κ = T = 1`, `v = 2`, `u = 1/2`, where
`ω − κ v u = 0` so `sinc = 1`; the spectrum is `4 · 4 · (3/4) / (16π³) = 3/(4π³)`. -/
example : cherenkovPoyntingSpectrum 1 1 1 1 2 1 (1 / 2) = 3 / (4 * Real.pi ^ 3) := by
  rw [cherenkov_poynting_spectrum_eq _ _ _ _ _ _ _ one_ne_zero one_ne_zero]
  have hmax : max (0 : ℝ) (1 - (1 / 2) ^ 2) = 3 / 4 := by norm_num
  have hsinc : Real.sinc ((1 - 1 * 2 * (1 / 2)) * 1) = 1 := by norm_num [Real.sinc_zero]
  rw [hmax, hsinc]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The headline Frank–Tamm limit above threshold (`v = 2`, `c = n = 1`, `q = μ = ω = 1`): the
per-length track spectrum tends to `frankTamm = (1/(4π)) (1 − 1/4) = 3/(16π)`. -/
example : Filter.Tendsto (fun T => cherenkovTrackSpectrumPerLength 1 1 1 (1 * 1 / 1) 2 T)
    Filter.atTop (nhds (3 / (16 * Real.pi))) := by
  have h := frankTamm_of_radiation_zone_track 1 1 1 2 1 1 one_pos one_pos two_pos one_pos one_pos
  have hval : frankTamm 1 1 1 2 1 1 = 3 / (16 * Real.pi) := by
    unfold frankTamm
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [if_pos (by norm_num), hval] at h
  exact h

end CoelestisTest.Electromagnetism
