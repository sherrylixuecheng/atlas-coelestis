import Coelestis.AdvancedQuantum.JostPartialWaveOneHighEnergy

/-!
# Tests for `JostPartialWaveOneHighEnergy` (`jostFunction1_levinson_unconditional`)

1. Witness: the free potential `V = 0` on `[0, 1]` with `B = 0` and `k = 1` satisfies all
   hypotheses of `regularSolution1_norm_le` and `jostFunction1_add_one_norm_le` together.
2. Known answer: the free `ℓ = 1` Jost function is `-1`. `jostFunction1_add_one_norm_le` with `B = 0` gives
   `F₁(k) = -1` for every `k` with `Im k ≥ 0` and `‖k‖ ≥ 1`.
3. Known answer: for `V = 0` the Volterra equation `regularSolution1_volterra` returns the Riccati–Bessel form of the
   free regular solution, `φ₁(k, r) = 3 (sin kr - kr cos kr) / (k³ r)`.
-/

set_option autoImplicit false

open Set Complex Filter Topology

namespace Coelestis.AdvancedQuantum.JostPartialWaveOneHighEnergyTest

open Coelestis.AdvancedQuantum

/-- The hypotheses of `regularSolution1_norm_le`/`jostFunction1_add_one_norm_le` hold together for `V = 0`, `R = 1`, `B = 0`, `k = 1`. -/
lemma free_hypotheses_witness :
    ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ‖(fun _ : ℝ => (0 : ℂ)) r‖ ≤ 0) ∧
      0 ≤ (1 : ℂ).im ∧ (1 : ℂ) ≠ 0 ∧ 1 ≤ (1 : ℝ) * ‖(1 : ℂ)‖ ∧ (0 : ℝ) ≤ ‖(1 : ℂ)‖ ^ 2 ∧
      8 * 0 * 1 ≤ ‖(1 : ℂ)‖ := by
  refine ⟨continuousOn_const, fun _ _ => by simp, by simp, one_ne_zero, by simp, by positivity,
    by simp⟩

/-- Known answer: the free `ℓ = 1` Jost function is `-1` on the closed upper half-plane outside
the unit disc. -/
lemma free_jost_eq_neg_one (k : ℂ) (hk : 0 ≤ k.im) (hk1 : 1 ≤ ‖k‖) :
    jostFunction1 1 (fun _ => 0) k = -1 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hk1
    linarith
  have h := jostFunction1_add_one_norm_le 1 (fun _ => 0) one_pos continuousOn_const 0
    (fun _ _ => by simp) k hk hk0 (by rw [one_mul]; exact hk1) (by positivity)
    (by rw [mul_zero, zero_mul]; exact norm_nonneg _)
  rw [mul_zero, zero_mul, zero_div] at h
  linear_combination norm_le_zero_iff.mp h

/-- Known answer: for `V = 0` the regular solution is `3 (sin kr - kr cos kr) / (k³ r)`. -/
lemma free_regular_solution (k : ℂ) (hk : k ≠ 0) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    regularSolution1 1 (fun _ => 0) k r =
      3 * (sin (k * r) - k * r * cos (k * r)) / (k ^ 3 * r) := by
  rw [regularSolution1_volterra 1 (fun _ => 0) one_pos continuousOn_const k hk hr]
  simp only [mul_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  have hs : sin (k * r) = (exp (I * (-k) * r) - exp (I * k * r)) * I / 2 := by
    have h := Complex.two_sin (k * r)
    rw [show -(k * r) * I = I * (-k) * r by ring, show k * r * I = I * k * r by ring] at h
    linear_combination h / 2
  have hc : cos (k * r) = (exp (I * k * r) + exp (I * (-k) * r)) / 2 := by
    have h := Complex.two_cos (k * r)
    rw [show -(k * r) * I = I * (-k) * r by ring, show k * r * I = I * k * r by ring] at h
    linear_combination h / 2
  rw [hs, hc]
  unfold freeRegularSolution1 exteriorSolution1
  field_simp
  ring

end Coelestis.AdvancedQuantum.JostPartialWaveOneHighEnergyTest
