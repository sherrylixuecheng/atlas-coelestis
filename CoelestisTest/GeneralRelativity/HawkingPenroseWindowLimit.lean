import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit

open Set Filter Topology
namespace Coelestis.GeneralRelativity

example : ∃ g ∈ Icc (0 : ℝ) 1, ∀ _ : ℕ, g = 0 := by
  exact hawking_penrose_maximizing_window_limit isCompact_Icc (fun _ g => g)
    (fun _ => continuous_id) (fun _ => ⟨0, by simp, fun _ _ => rfl⟩)

example : (1 : ℝ) - 0 > 0 := by norm_num

end Coelestis.GeneralRelativity
