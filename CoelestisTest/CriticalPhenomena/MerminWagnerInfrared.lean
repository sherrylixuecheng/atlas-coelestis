import Coelestis.CriticalPhenomena.MerminWagnerInfrared

/-!
# Two-dimensional Mermin–Wagner infrared bound tests

At unit stiffness, radius and mass, the radial integral is half of log 2.
The identically zero order parameter satisfies the infrared bound at a positive
stiffness, radius, and mass coefficient.
-/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

example : merminWagnerRadialIntegral 1 1 1 = Real.log 2 / 2 := by
  rw [merminWagnerRadialIntegral_eq 1 1 1 (by norm_num) (by norm_num)]
  norm_num [Real.log_one]

example : ∃ m : ℝ → ℝ,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), m h ^ 2 * merminWagnerRadialIntegral 1 1 h ≤ 1 := by
  refine ⟨fun _ => 0, Filter.Eventually.of_forall (fun h => ?_)⟩
  norm_num

/-- A nonzero order parameter m(h) = h meets the infrared bound with constant 1 on
(0, 1): using log(1 + h) ≤ h and −log h ≤ 1/h, h² · I(1, 1, h) ≤ (h³ + h)/2 ≤ 1.
The theorem then forces m(h) → 0, as it must. -/
private theorem linearOrder_infrared_bound :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ 2 * merminWagnerRadialIntegral 1 1 (1 * h) ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
  have hpos : 0 < h := hh.1
  rw [merminWagnerRadialIntegral_eq 1 1 (1 * h) one_pos (by linarith)]
  have h1 : Real.log (1 * 1 ^ 2 + 1 * h) ≤ h := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 * 1 ^ 2 + 1 * h by linarith)
    linarith
  have h2 : -Real.log (1 * h) ≤ 1 / h := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / h by positivity)
    rw [one_div, Real.log_inv] at this
    rw [one_mul, one_div]
    linarith
  have hL : Real.log (1 * 1 ^ 2 + 1 * h) - Real.log (1 * h) ≤ h + 1 / h := by
    rw [sub_eq_add_neg]
    exact add_le_add h1 h2
  have hMul := mul_le_mul_of_nonneg_left hL (sq_nonneg h)
  have hExpand : h ^ 2 * (h + 1 / h) = h ^ 3 + h := by field_simp <;> ring
  have hCube : h ^ 3 ≤ 1 := pow_le_one₀ hpos.le hh.2.le
  have hGoal : h ^ 2 * ((Real.log (1 * 1 ^ 2 + 1 * h) - Real.log (1 * h)) / (2 * 1)) =
      h ^ 2 * (Real.log (1 * 1 ^ 2 + 1 * h) - Real.log (1 * h)) / 2 := by ring
  rw [hGoal]
  linarith [hh.2]

example : (fun h : ℝ => h) 1 ≠ 0 ∧
    Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  ⟨one_ne_zero, merminWagner_tendsto_zero_of_infrared_bound (fun h => h) 1 1 1 1
    one_pos one_pos one_pos linearOrder_infrared_bound⟩

end Coelestis.CriticalPhenomena
