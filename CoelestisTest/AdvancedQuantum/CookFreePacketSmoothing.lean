import Coelestis.AdvancedQuantum.CookFreePacketSmoothing

section

open Coelestis.AdvancedQuantum

-- Equal incoming amplitudes attain the factor of two at x = 0.
example (φ : ℝ → ℂ) (t : ℝ) :
    ‖cookRightPacket φ 0 t + cookRightPacket φ (-0) t‖ ^ 2 =
      2 * (‖cookRightPacket φ 0 t‖ ^ 2 + ‖cookRightPacket φ 0 t‖ ^ 2) := by
  rw [neg_zero, ← two_mul, norm_mul]
  norm_num
  <;> ring

end

section

open Coelestis.AdvancedQuantum MeasureTheory Set
open scoped ContDiff

example (x t : ℝ) : cookRightPacket (fun _ => 0) x t = 0 := by
  simp [cookRightPacket]

example (φ : ℝ → ℂ) (x E : ℝ) : ‖cookEnergyProfile φ x E‖ = ‖φ E‖ := by
  simp [cookEnergyProfile, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

-- A nonzero smooth energy packet supported away from the threshold.
example : ∃ φ : ℝ → ℂ, φ 3 = 1 ∧ ∀ x : ℝ,
    (∫ t, ‖cookRightPacket φ x t‖ ^ 2) = ∫ E, ‖φ E‖ ^ 2 := by
  let b : ContDiffBump (3 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ := fun E : ℝ => (b E : ℂ)
  have hc : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport φ :=
    HasCompactSupport.comp_left b.hasCompactSupport Complex.ofReal_zero
  have hz (E : ℝ) (h : E < (1 : ℝ)^2) : φ E = 0 := by
    have hd : b.rOut ≤ dist E 3 := by
      change 2 ≤ dist E 3
      rw [Real.dist_eq]
      linarith [neg_le_abs (E - 3)]
    simp [φ, b.zero_of_le_dist hd]
  refine ⟨φ, ?_, cook_free_time_mass zero_lt_one φ hc hs hz⟩
  simp [φ, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]

end
