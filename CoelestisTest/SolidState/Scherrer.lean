import Coelestis.SolidState.Scherrer
import ChemPaperLib.MaterialsAndSolidState.Crystallography

/-!
# Tests for SS-26 · Scherrer first-zero size broadening

Two unit-spaced planes have cancelling amplitudes at q = π. The first positive-order
Bragg center at wavelength one and θ = π/6 has q = 2π, normalized intensity one,
and first reciprocal zeros at π and 3π. At this center the linearized angular
first zeros have separation 2/√3 in radians.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

private theorem two_plane_bragg :
    scherrerTransfer 1 (2 * (Real.pi / 6)) = 2 * Real.pi := by
  have hBragg := (ChemPaperLib.MaterialsAndSolidState.Crystallography.bragg_iff_laue
    1 1 (Real.pi / 6) 1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.sin_pi_div_six]; norm_num) (Real.sin_le_one _)).mp (by
      rw [Real.sin_pi_div_six]
      norm_num)
  unfold scherrerTransfer
  rw [show 2 * (Real.pi / 6) / 2 = Real.pi / 6 by ring]
  simpa using hBragg

/-- Direct evaluation of the two phase factors at q = π. -/
example : scherrerAmplitude 2 1 Real.pi = 0 := by
  simp only [scherrerAmplitude, mul_one, mul_comm Complex.I, Complex.exp_pi_mul_I,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- The first positive-order Bragg center has normalized intensity one. -/
example : scherrerIntensity 2 1 (scherrerTransfer 1 (2 * (Real.pi / 6))) = 1 := by
  apply (scherrer_peak 2 1 _ 1 (by decide) ?_).1
  rw [two_plane_bragg]
  norm_num

/-- The two nearest reciprocal zeros around the first positive-order center. -/
example : scherrerIntensity 2 1 (3 * Real.pi) = 0 ∧
    scherrerIntensity 2 1 Real.pi = 0 := by
  have h := scherrer_first_zeros 2 1 (2 * Real.pi) 1 (by decide) (by norm_num) (by norm_num)
  have hz : 2 * Real.pi / ((2 : ℝ) * 1) = Real.pi := by ring
  change scherrerIntensity 2 1 (2 * Real.pi + 2 * Real.pi / ((2 : ℝ) * 1)) = 0 ∧
    scherrerIntensity 2 1 (2 * Real.pi - 2 * Real.pi / ((2 : ℝ) * 1)) = 0 ∧ _ at h
  rw [hz, show 2 * Real.pi + Real.pi = 3 * Real.pi by ring,
    show 2 * Real.pi - Real.pi = Real.pi by ring] at h
  exact ⟨h.1, h.2.1⟩

/-- The angular hypotheses are attained at the first positive-order center. -/
example : ∃ a : ℝ, 0 < a ∧
    scherrerLinearizedIntensity 2 1 1 (Real.pi / 6) a = 0 ∧
    scherrerLinearizedIntensity 2 1 1 (Real.pi / 6) (-a) = 0 ∧
    a - (-a) = 2 / Real.sqrt 3 := by
  have hcos : 0 < Real.cos (Real.pi / 6) := by
    rw [Real.cos_pi_div_six]
    positivity
  have h := scherrer_linearized_width 2 1 1 (Real.pi / 6) 1 (by decide) (by norm_num)
    (by norm_num) hcos (by rw [two_plane_bragg]; norm_num)
  let a := 1 / ((2 : ℝ) * 1 * Real.cos (Real.pi / 6))
  refine ⟨a, by unfold a; positivity, h.1, h.2.1, ?_⟩
  calc
    a - (-a) = 2 * 1 / ((2 : ℝ) * 1 * Real.cos (Real.pi / 6)) := h.2.2.2
    _ = 2 / Real.sqrt 3 := by rw [Real.cos_pi_div_six]; ring

end Coelestis.SolidState.Test
