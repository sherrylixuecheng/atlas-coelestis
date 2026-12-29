import Coelestis.AdvancedQuantum.AharonovBohmPlanarAmplitude

/-! Non-vacuity witnesses and known answers for the phase shift and the planar amplitude
(QA-11.6, QA-11.7). -/

set_option autoImplicit false

open Filter Complex
open scoped Topology

namespace Coelestis.AdvancedQuantum

/-- Known answer: at half flux the channels `m = 1` and `m = 0` have phase shifts `±π/4`. -/
theorem abTestPhaseShift_half :
    abPhaseShift (1 / 2) 1 = Real.pi / 4 ∧ abPhaseShift (1 / 2) 0 = -(Real.pi / 4) := by
  unfold abPhaseShift
  constructor
  · rw [show |((1 : ℤ) : ℝ)| = 1 by norm_num, show |((1 : ℤ) : ℝ) - 1 / 2| = 1 / 2 by norm_num]
    ring
  · rw [show |((0 : ℤ) : ℝ)| = 0 by norm_num, show |((0 : ℤ) : ℝ) - 1 / 2| = 1 / 2 by norm_num]
    ring

/-- Witness and known answer (`α = 1/2`, `m = 1`, `k = 1`): the asymptotic amplitudes of the AB
channel and of the free channel exist (QA-11.4), and QA-11.6 multiplies the free
outgoing/incoming ratio by `e^{2iδ₁} = e^{iπ/2} = i`. -/
theorem abTestRatio_half :
    ∃ A B C A₀ B₀ C₀ : ℝ,
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |((1 : ℤ) : ℝ) - 1 / 2| 1 r -
        (A * Real.cos (1 * r) + B * Real.sin (1 * r))| ≤ C / r) ∧
      (∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |((1 : ℤ) : ℝ)| 1 r -
        (A₀ * Real.cos (1 * r) + B₀ * Real.sin (1 * r))| ≤ C₀ / r) ∧
      ((A : ℂ) - B * I) / ((A : ℂ) + B * I) = I * (((A₀ : ℂ) - B₀ * I) / ((A₀ : ℂ) + B₀ * I)) := by
  obtain ⟨A, B, C, -, hAB⟩ := (ab_channel_regular_exists_every_flux (1 / 2) 1 1 one_pos).1
  obtain ⟨A₀, B₀, C₀, -, hAB₀⟩ := (ab_channel_regular_exists_every_flux 0 1 1 one_pos).1
  have hAB₀' : ∀ r, 1 ≤ r → |Real.sqrt r * abBesselSeries |((1 : ℤ) : ℝ)| 1 r -
      (A₀ * Real.cos (1 * r) + B₀ * Real.sin (1 * r))| ≤ C₀ / r := by
    simpa only [sub_zero] using hAB₀
  have hchar : abPlanarCharacter (1 / 2) 1 = I := by
    rw [← (ab_phase_shift_character (1 / 2) 1 1 one_pos).1, abTestPhaseShift_half.1,
      show 2 * ((Real.pi / 4 : ℝ) : ℂ) * I = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  refine ⟨A, B, C, A₀, B₀, C₀, hAB, hAB₀', ?_⟩
  have h := ((ab_phase_shift_character (1 / 2) 1 1 one_pos).2.1 A B C A₀ B₀ C₀ hAB hAB₀').2
  rwa [hchar] at h

/-- Known answer: at half flux and backward scattering (`θ = π`, `k = 1`) the Abel-regulated
intensity tends to `1/(2π)`, the maximum of `sin²(πα)/(2πk sin²(θ/2))`. -/
theorem abTestBackward_half (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n < 1)
    (hlim : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ‖∑' m : ℤ, (cexp (2 * (abPhaseShift (1 / 2) m : ℂ) * I) - 1) *
        ((r n : ℝ) : ℂ) ^ m.natAbs * cexp (I * ((m : ℂ) * (Real.pi : ℂ)))‖ ^ 2 /
        (2 * Real.pi * 1)) atTop (𝓝 (1 / (2 * Real.pi))) := by
  have hθ : Real.sin (Real.pi / 2) ≠ 0 := by rw [Real.sin_pi_div_two]; exact one_ne_zero
  have h := ((ab_planar_amplitude_abel (α := 1 / 2) (by norm_num) (by norm_num) one_pos
    Real.pi).2 hθ r hr hr₁ hlim).2
  convert h using 2
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  ring

end Coelestis.AdvancedQuantum
