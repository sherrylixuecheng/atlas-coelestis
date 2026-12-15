import Coelestis.Spectroscopy.MirrorImageRule

/-!
# Tests for SP-15 · Mirror-image rule (displaced harmonic model)

1. **The hypotheses can hold together** (the statements are not vacuous): for every displacement
   `d`, VR-08's coherent state `fcAmplitude d` is a normalized lower-state ground state in the
   upper basis and `fcAmplitude (−d)` a normalized upper-state ground state in the lower basis, so
   `mirrorImage_of_states` applies to them; `ħω = 1 ≠ 0` satisfies the line-separation hypothesis.
2. **Known answer**: with `d = √2` (Huang–Rhys factor `S = 1`), `E₀₀ = 2`, `ħω = 1/2`, the
   absorption 0–1 line at `5/2` and the emission 0–1 line at `3/2` both have weight `e^{−1}`,
   and the 0–0 line has weight `e^{−1}` in both spectra.
3. **Known answer**: with no displacement (`d = 0`, `S = 0`) the whole emission intensity sits in
   the 0–0 line at `E₀₀`, and the emission 0–1 line has weight `0`.
-/

namespace Coelestis.Spectroscopy.Test

open Coelestis.Spectroscopy Coelestis.VibrationRotation

/-- Test 1: the ground-state hypotheses of `mirrorImage_of_states` are satisfiable. -/
example (E00 hw d E : ℝ) :
    stickSpectrum (fun k => E00 - k * hw)
        (fun k => ‖(fcAmplitude (-d)).coeff (Finsupp.single () k)‖ ^ 2) E =
      stickSpectrum (fun k => E00 + k * hw)
        (fun k => ‖(fcAmplitude d).coeff (Finsupp.single () k)‖ ^ 2) (2 * E00 - E) :=
  mirrorImage_of_states E00 hw d (fcAmplitude d) (fcAmplitude (-d))
    (lowerLowering_fcAmplitude d) (fcFactor_hasSum_one d)
    (lowerLowering_fcAmplitude (-d)) (fcFactor_hasSum_one (-d)) E

/-- Test 1: with `ħω = 1` both spectra are normalized. -/
example (E00 d : ℝ) :
    HasSum (absorptionSpectrum E00 1 d) 1 ∧ HasSum (emissionSpectrum E00 1 d) 1 :=
  ⟨absorptionSpectrum_hasSum_one E00 1 d one_ne_zero,
    emissionSpectrum_hasSum_one E00 1 d one_ne_zero⟩

private lemma huangRhys_sqrt2 : huangRhys (Real.sqrt 2) = 1 := by
  simp [huangRhys]

/-- Test 2: `S = 1`, absorption 0–1 line at `E₀₀ + ħω = 5/2` has weight `e^{−1}`. -/
example : absorptionSpectrum 2 (1 / 2) (Real.sqrt 2) (5 / 2) = Real.exp (-1) := by
  have h := absorptionSpectrum_apply 2 (1 / 2) (Real.sqrt 2) (by norm_num) 1
  rw [huangRhys_sqrt2] at h
  norm_num at h
  exact h

/-- Test 2: `S = 1`, emission 0–1 line at `E₀₀ − ħω = 3/2` has weight `e^{−1}`. -/
example : emissionSpectrum 2 (1 / 2) (Real.sqrt 2) (3 / 2) = Real.exp (-1) := by
  have h := emissionSpectrum_apply 2 (1 / 2) (Real.sqrt 2) (by norm_num) 1
  rw [huangRhys_sqrt2] at h
  norm_num at h
  exact h

/-- Test 2: `S = 1`, the 0–0 line has weight `e^{−1}` in emission. -/
example : emissionSpectrum 2 (1 / 2) (Real.sqrt 2) 2 = Real.exp (-1) := by
  have h := emissionSpectrum_apply 2 (1 / 2) (Real.sqrt 2) (by norm_num) 0
  rw [huangRhys_sqrt2] at h
  norm_num at h
  exact h

/-- Test 3: no displacement, all emission intensity in the 0–0 line. -/
example (E00 : ℝ) : emissionSpectrum E00 1 0 E00 = 1 := by
  have h := emissionSpectrum_apply E00 1 0 one_ne_zero 0
  norm_num [huangRhys] at h
  exact h

/-- Test 3: no displacement, the emission 0–1 line is dark. -/
example (E00 : ℝ) : emissionSpectrum E00 1 0 (E00 - 1) = 0 := by
  have h := emissionSpectrum_apply E00 1 0 one_ne_zero 1
  norm_num [huangRhys] at h
  exact h

end Coelestis.Spectroscopy.Test
