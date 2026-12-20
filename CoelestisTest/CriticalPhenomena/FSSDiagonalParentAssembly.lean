import Coelestis.CriticalPhenomena.FSSDiagonalParentAssembly
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
example :
    0 ≤ Real.exp (∑ k ∈ (∅ : Finset Empty), (0 : ℝ) * ((0 : Empty → Fin 1 → ℝ) k 0 * ((0 : Empty → Fin 1 → ℝ) k 0))) := by
  simpa using
    (fss_parent_diagonal_nonneg (S := (∅ : Finset Empty)) (J := fun _ => (0 : ℝ))
      (hJ := by simp) (u := fun _ _ => (0 : ℝ)) (i := (0 : Fin 1)))
#check fss_parent_diagonal_nonneg
end Coelestis.CriticalPhenomena
