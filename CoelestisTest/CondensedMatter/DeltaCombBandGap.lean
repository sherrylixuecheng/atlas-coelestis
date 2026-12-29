import Coelestis.CondensedMatter.DeltaCombBandGap

open Coelestis.CondensedMatter

open Filter Topology

example : deltaCombDiscriminant 1 Real.pi = -1 :=
  (delta_comb_first_gap_edge (P := 1) (by norm_num)).1

example : ∀ᶠ x in 𝓝[>] Real.pi, 1 < |deltaCombDiscriminant 1 x| :=
  (delta_comb_first_gap_edge (P := 1) (by norm_num)).2.2

/-! CD-39 restore: every gap edge. -/

-- Known answer: at `x = 2π` the discriminant is `+1`.
example : deltaCombDiscriminant 1 (2 * Real.pi) = 1 := by
  have h := (delta_comb_gap_edges (P := 1) one_pos 2 (by norm_num)).1
  norm_num at h
  exact h

-- Non-vacuity: the second gap `(2π, b)` has an upper edge below `3π` where the band resumes.
example : ∃ b : ℝ, 2 * Real.pi < b ∧ b < 3 * Real.pi ∧ deltaCombDiscriminant 1 b = 1 := by
  obtain ⟨b, h1, h2, h3, -, -⟩ := (delta_comb_gap_edges (P := 1) one_pos 2 (by norm_num)).2.2
  refine ⟨b, by norm_num at h1; linarith, by norm_num at h2; linarith, by norm_num at h3; exact h3⟩
