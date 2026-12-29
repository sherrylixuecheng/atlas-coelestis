import CoelestisStatements.QuantumFieldTheory.UnruhSingleModeDetector

/-! QF-24 · Nonzero transition and Gibbs population for a resonant π/2 pulse. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private theorem pulse_emission_pos :
    0 < unruhDetectorEmission (Real.log 2) (Real.pi / 2) := by
  apply unruh_detector_single_mode_emission_pos _ _
    (Real.log_pos (by norm_num))
  rw [Real.sin_pi_div_two]
  exact one_ne_zero

example : 0 < unruhDetectorEmission (Real.log 2) (Real.pi / 2) ∧
    unruhDetectorExcitation (Real.log 2) (Real.pi / 2) =
      (1 / 2) * unruhDetectorEmission (Real.log 2) (Real.pi / 2) := by
  refine ⟨pulse_emission_pos, ?_⟩
  have h := unruh_detector_single_mode_balance (Real.log 2) (Real.pi / 2)
    (Real.log_pos (by norm_num))
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  simpa only [one_div] using h

example (p : ℝ) :
    p * (1 - unruhDetectorEmission (Real.log 2) (Real.pi / 2)) +
      (1 - p) * unruhDetectorExcitation (Real.log 2) (Real.pi / 2) = p ↔ p = 1 / 3 := by
  have h := unruh_detector_single_mode_gibbs (Real.log 2) (Real.pi / 2) p
    (Real.log_pos (by norm_num)) pulse_emission_pos
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

end Coelestis.QuantumFieldTheory
