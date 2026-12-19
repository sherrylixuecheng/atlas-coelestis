import Coelestis.SoftMatter.OnsagerGlobalThreshold

/-! PS-13 tests for the global threshold of a two-state energy. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

private def entropy (x : Bool) : ℝ := if x then 1 else 0
private def gain (x : Bool) : ℝ := if x then 1 else 0

example : ∀ x, (1 / 2 : ℝ) * gain x ≤ entropy x := by
  intro x
  cases x <;> norm_num [gain, entropy]

example :
    ∃ threshold : ℝ, threshold = 1 ∧
      ∀ c : ℝ, 0 ≤ c → ((∀ x, 0 ≤ entropy x - c * gain x) ↔ c ≤ threshold) := by
  have hE (x : Bool) : 0 ≤ entropy x := by cases x <;> norm_num [entropy]
  have hD (x : Bool) : (1 / 2 : ℝ) * gain x ≤ entropy x := by
    cases x <;> norm_num [entropy, gain]
  have hT : ∃ x, entropy x < 2 * gain x := ⟨true, by norm_num [entropy, gain]⟩
  obtain ⟨t, ht, _, h⟩ :=
    onsager_global_threshold_from_gain entropy gain (1 / 2) 2 (by norm_num) hE hD hT
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht
  have hUpper := ((h t ht0).mpr le_rfl) true
  norm_num [entropy, gain] at hUpper
  have hLower : 1 ≤ t := (h 1 (by norm_num)).mp (by
    intro x
    cases x <;> norm_num [entropy, gain])
  exact ⟨t, le_antisymm (by linarith) hLower, h⟩

end Coelestis.SoftMatter
