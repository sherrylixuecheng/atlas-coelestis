import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit

set_option autoImplicit false
namespace Coelestis.GeneralRelativity

/-- The supplied compact-window hypotheses rule out completeness on all initial data. -/
theorem hawking_penrose_no_complete_initial_data
    {G : Type*} [TopologicalSpace G] {K : Set G} (hk : IsCompact K)
    (loss : ℕ → G → ℝ) (hc : ∀ n, Continuous (loss n))
    (hseg : ∀ n : ℕ, ∃ g ∈ K, ∀ j ≤ n, loss j g = 0)
    (complete : G → Prop)
    (hfocus : ∀ g ∈ K, complete g → ∃ j, 0 < loss j g) :
    ¬ ∀ g ∈ K, complete g := by
  intro hAll
  obtain ⟨g, hg, hZero, hnc⟩ :=
    hawking_penrose_incomplete_window_limit hk loss hc hseg complete hfocus
  exact hnc (hAll g hg)

end Coelestis.GeneralRelativity
