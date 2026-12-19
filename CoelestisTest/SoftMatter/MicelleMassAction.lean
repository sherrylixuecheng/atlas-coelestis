import Coelestis.SoftMatter.MicelleMassAction

/-! A finite mass-action witness above the critical concentration. -/

example : (3 : ℝ) = 1 + (2 : ℝ) * (1 : ℝ) ^ (2 : ℕ) := by norm_num

example : ∃! x : ℝ, 0 ≤ x ∧ 3 = x + (2 : ℝ) * x ^ 2 := by
  simpa using Coelestis.SoftMatter.micelle_unique 3 (by norm_num) 2

example : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) := by
  apply Coelestis.SoftMatter.micelle_dilute_limit 0 _ le_rfl zero_lt_one (fun _ => le_rfl)
  intro n
  cases n <;> simp
