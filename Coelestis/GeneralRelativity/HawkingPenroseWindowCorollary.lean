import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit
namespace Coelestis.GeneralRelativity
/-- A zero-loss window is incompatible with completeness under the supplied focusing witness. -/
theorem hawking_penrose_zero_loss_incomplete
    {G : Type*} [TopologicalSpace G] {K : Set G} (hk : IsCompact K)
    (loss : ℕ → G → ℝ) (hc : ∀ n, Continuous (loss n))
    (hseg : ∀ n : ℕ, ∃ g ∈ K, ∀ j ≤ n, loss j g = 0)
    (complete : G → Prop) (hfocus : ∀ g ∈ K, complete g → ∃ j, 0 < loss j g) :
    ∃ g ∈ K, ¬ complete g := by
  obtain ⟨g, hg, _, hnc⟩ := hawking_penrose_incomplete_window_limit hk loss hc hseg complete hfocus
  exact ⟨g, hg, hnc⟩
end Coelestis.GeneralRelativity
