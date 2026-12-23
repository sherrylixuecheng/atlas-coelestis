import Coelestis.Nonequilibrium.CramerClosedSet

open Set Filter Topology
open MeasureTheory ProbabilityTheory
namespace Coelestis.Nonequilibrium

example : ∃ s : Finset (Set.univ : Set ℝ), ∀ x ∈ Set.Ici (2 : ℝ),
    ∃ t ∈ s, 1 < t.val * x - 0 := by
  refine cramer_closed_cover _ isClosed_Ici (fun _ => 0) _ 1
    (p := 1) (m := -1) (by norm_num) (by norm_num) (mem_univ _) (mem_univ _) ?_
  intro x hx
  exact ⟨1, mem_univ _, by change 2 ≤ x at hx; linarith⟩

/-- Standard Gaussian cumulant generating function `Λ t = t²/2`, closed set `F = [2, ∞)` and
rate `r = 3/2`: a finite set of tilts covers `F`. -/
example : ∃ s : Finset (Set.univ : Set ℝ), ∀ x ∈ Set.Ici (2 : ℝ),
    ∃ t ∈ s, 3 / 2 < t.val * x - t.val ^ 2 / 2 := by
  refine cramer_closed_cover _ isClosed_Ici (fun t => t ^ 2 / 2) _ (3 / 2)
    (p := 1) (m := -1) (by norm_num) (by norm_num) (mem_univ _) (mem_univ _) ?_
  intro x hx
  exact ⟨2, mem_univ _, by change 2 ≤ x at hx; linarith⟩

end Coelestis.Nonequilibrium
