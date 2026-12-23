import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit

open Set Filter Topology
namespace Coelestis.GeneralRelativity

example : ∃ g ∈ Icc (0 : ℝ) 1, ∀ _ : ℕ, g = 0 := by
  exact hawking_penrose_maximizing_window_limit isCompact_Icc (fun _ g => g)
    (fun _ => continuous_id) (fun _ => ⟨0, by simp, fun _ _ => rfl⟩)

-- Arithmetic check only (uses no project definition or theorem); kept by owner decision. The
-- witness of the incompleteness corollary is the next example.
example : (1 : ℝ) - 0 > 0 := by norm_num

/-- Witness of `hawking_penrose_incomplete_window_limit`. Candidates `g ∈ [0, 1]`, window losses
`loss j g = j g` (zero in every window only at `g = 0`), and "complete" read as `g ≠ 0`: every
complete candidate has a strictly positive loss in window `1`, and every finite segment of windows
is lossless at `g = 0`. The corollary extracts a lossless, incomplete candidate. -/
example : ∃ g ∈ Icc (0 : ℝ) 1, (∀ j : ℕ, (j : ℝ) * g = 0) ∧ ¬ g ≠ 0 :=
  hawking_penrose_incomplete_window_limit isCompact_Icc (fun j g => (j : ℝ) * g)
    (fun _ => continuous_const.mul continuous_id)
    (fun _ => ⟨0, by simp, fun _ _ => by simp⟩)
    (fun g => g ≠ 0)
    (fun g hg hne => ⟨1, by
      have : 0 < g := lt_of_le_of_ne hg.1 (Ne.symm hne)
      simpa using this⟩)

end Coelestis.GeneralRelativity
