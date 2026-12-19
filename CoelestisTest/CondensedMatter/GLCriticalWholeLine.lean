import Coelestis.CondensedMatter.GLCriticalWholeLine

open Coelestis.CondensedMatter Filter
open scoped Topology

example : glParam 0 = Real.exp (-1) := by simp [glParam]

example : 0 < glClockRate 0 := lt_of_lt_of_le (by norm_num) (gl_clock_rate_lower 0)

example : ∃ f : ℝ → ℝ, Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) := by
  obtain ⟨f,_,_,_,_,h₁,h₀,_⟩ := gl_critical_whole_line
  exact ⟨f,h₁,h₀⟩
