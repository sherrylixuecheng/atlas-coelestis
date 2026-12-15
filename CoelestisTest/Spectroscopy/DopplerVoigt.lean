import Coelestis.Spectroscopy.DopplerVoigt

/-!
# Tests for SP-12 · Doppler (Gaussian) and Voigt line broadening

1. **Known answers for the definitions** (units `kB = T = m = c = ν₀ = 1`): the emitter at rest is
   not shifted, `dopplerShift 1 1 0 = 1`; the Doppler width is `σ_D = 1`; the peak of the Doppler
   profile is `1/√(2π)`; the FWHM is `√(8 ln 2)`; the peak of the unit Lorentzian is `1/π`.
2. **Known answer from the theorems**: at `ν = ν₀ + Δν_D/2` the Doppler profile is half its peak.
3. **The hypotheses can hold together**: all hypotheses of every theorem are met in the units of
   test 1 with `γ = σ = 1`, e.g. the push-forward identity and `∫ V = 1`.
-/

namespace Coelestis.Spectroscopy.Test

open Coelestis.Spectroscopy MeasureTheory Real

/-- Test 1: an emitter at rest is seen at its rest frequency. -/
example : dopplerShift 1 1 0 = 1 := by norm_num [dopplerShift]

/-- Test 1: the Doppler width in units `kB = T = m = c = ν₀ = 1`. -/
example : dopplerWidth 1 1 1 1 1 = 1 := by norm_num [dopplerWidth]

/-- Test 1: the peak of the Doppler profile is `1/√(2π)`. -/
example : dopplerProfile 1 1 1 1 1 1 = √(1 / (2 * π)) := by norm_num [dopplerProfile]

/-- Test 1: the Doppler FWHM is `√(8 ln 2)`. -/
example : dopplerFWHM 1 1 1 1 1 = √(8 * log 2) := by norm_num [dopplerFWHM]

/-- Test 1: the unit Lorentzian has peak `1/π`. -/
example : lorentzLine 1 0 0 = 1 / π := by rw [lorentzLine_eq]; norm_num

/-- Test 2: at `ν₀ + Δν_D/2` the Doppler profile is half its maximum. -/
example : dopplerProfile 1 1 1 1 1 (1 + dopplerFWHM 1 1 1 1 1 / 2) =
    dopplerProfile 1 1 1 1 1 1 / 2 := by
  rw [dopplerProfile_half_max_iff one_pos one_pos one_pos one_pos one_pos, add_sub_cancel_left,
    abs_of_nonneg (by unfold dopplerFWHM; positivity)]

/-- Test 3: the Doppler push-forward hypotheses hold together. -/
example : (maxwellVelocity 1 1 1).map (dopplerShift 1 1) =
    volume.withDensity fun ν => ENNReal.ofReal (dopplerProfile 1 1 1 1 1 ν) :=
  maxwellVelocity_map_dopplerShift one_pos one_pos one_pos one_pos one_pos

/-- Test 3: the Voigt normalization hypotheses hold together. -/
example : ∫ ν, voigt 1 1 0 ν = 1 := integral_voigt one_ne_zero one_pos 0

/-- Test 3: the Doppler–Voigt profile in these units is nonnegative and normalized. -/
example : 0 ≤ voigt (dopplerWidth 1 1 1 1 1) 1 1 0 ∧
    ∫ ν, voigt (dopplerWidth 1 1 1 1 1) 1 1 ν = 1 :=
  ⟨voigt_nonneg _ one_pos 1 0,
    integral_voigt (by norm_num [dopplerWidth]) one_pos 1⟩

end Coelestis.Spectroscopy.Test
