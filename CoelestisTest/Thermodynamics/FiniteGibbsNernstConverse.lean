import Coelestis.Thermodynamics.FiniteGibbsNernstConverse

/-! TH-32 / TH-23 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.Thermodynamics

/-- Non-vacuity: equal degeneracy with different excited levels gives the Nernst limit. -/
example : Tendsto (fun β => finiteGibbsEntropy (fun b : Bool => if b then (1 : ℝ) else 0) β -
    finiteGibbsEntropy (fun b : Bool => if b then (2 : ℝ) else 0) β) atTop (𝓝 0) := by
  refine (finite_gibbs_nernst_iff _ _ ?_ ?_ ⟨false, rfl⟩ ⟨false, rfl⟩).mpr ?_
  · intro b
    cases b <;> norm_num
  · intro b
    cases b <;> norm_num
  · congr 1
    ext b
    cases b <;> norm_num

/-- Known answer: a doubly degenerate zero spectrum has probability `1/2` at any temperature. -/
example (β : ℝ) : finiteGibbsProbability (fun _ : Bool => (0 : ℝ)) β true = 1 / 2 := by
  norm_num [finiteGibbsProbability, Fintype.sum_bool]

end Coelestis.Thermodynamics
