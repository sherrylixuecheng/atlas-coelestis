import Coelestis.AdvancedQuantum.AharonovBohmForwardDistribution

/-! Constant Fourier test and nonzero forward mass at the endpoint of the flux interval. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum

private def constantTest (n : ℕ) : ℂ := if n = 0 then 1 else 0

private theorem constantTest_summable : Summable (fun n => ‖constantTest n‖) := by
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [constantTest, hn]

private theorem constantTest_sum : (∑' n, constantTest n) = 1 := by
  rw [tsum_eq_single 0]
  · simp [constantTest]
  · intro n hn
    simp [constantTest, hn]

example : Tendsto (fun r : ℝ => abForwardPairing 1 r constantTest (fun _ => 0))
    (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (-2)) := by
  have hR : ∀ᶠ r : ℝ in 𝓝[Set.Icc (0 : ℝ) 1] 1, 0 ≤ r ∧ r ≤ 1 :=
    self_mem_nhdsWithin
  have hT : Tendsto (fun r : ℝ => r) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 1) :=
    nhdsWithin_le_nhds
  have h := ab_forward_pairing_limit _ 1 (by norm_num) (by norm_num) _ constantTest (fun _ => 0)
    constantTest_summable (by simp) hR hT
  norm_num [constantTest_sum, Real.cos_pi, Real.sin_pi] at h ⊢ <;> exact h

/-- Two nonzero tests at half flux `α = 1/2`: `u = δ₀` (mode `0`) and `v = 2δ₀` (mode `1`).
With `cos(π/2) = 0` and `sin(π/2) = 1` the limit is
`(0 - 1)(1 + 2) + i·1·(2 - 1) = -3 + i`, so both the forward and the antisymmetric
ladder terms are visible. -/
example : Tendsto (fun r : ℝ => abForwardPairing (1 / 2) r constantTest
      (fun n => 2 * constantTest n))
    (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 (-3 + Complex.I)) := by
  have hR : ∀ᶠ r : ℝ in 𝓝[Set.Icc (0 : ℝ) 1] 1, 0 ≤ r ∧ r ≤ 1 :=
    self_mem_nhdsWithin
  have hT : Tendsto (fun r : ℝ => r) (𝓝[Set.Icc (0 : ℝ) 1] 1) (𝓝 1) :=
    nhdsWithin_le_nhds
  have hv : Summable (fun n => ‖2 * constantTest n‖) := by
    simpa [norm_mul] using constantTest_summable.mul_left 2
  have h := ab_forward_pairing_limit _ (1 / 2) (by norm_num) (by norm_num) _ constantTest
    (fun n => 2 * constantTest n) constantTest_summable hv hR hT
  have hc : Real.cos (Real.pi * (1 / 2)) = 0 := by rw [mul_one_div]; exact Real.cos_pi_div_two
  have hs : Real.sin (Real.pi * (1 / 2)) = 1 := by rw [mul_one_div]; exact Real.sin_pi_div_two
  rw [hc, hs, tsum_mul_left, constantTest_sum] at h
  convert h using 2
  push_cast
  ring

end Coelestis.AdvancedQuantum
