import Coelestis.CriticalPhenomena.FSSQuadraticParentAssembly
open Matrix
open scoped Matrix BigOperators
namespace Coelestis.CriticalPhenomena
example :
    0 ≤ (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ
      (((Matrix.of fun _ _ : Fin 1 => Real.exp 0) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
        (fun _ : Fin 1 => (1 : ℝ))) := by
  simpa using
    (fss_parent_quadratic_nonneg (S := (∅ : Finset Empty)) (J := fun _ => (0 : ℝ))
      (hJ := by simp) (u := fun _ _ => (0 : ℝ)) (a := fun _ => (1 : ℝ)))
#check fss_parent_quadratic_nonneg
end Coelestis.CriticalPhenomena
