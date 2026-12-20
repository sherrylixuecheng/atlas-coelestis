import Coelestis.CriticalPhenomena.FSSParentAssembly
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 800000
namespace Coelestis.CriticalPhenomena
example :
    let S : Finset Empty := ∅
    let J : Empty → ℝ := fun e => e.elim
    let u : Empty → Fin 1 → ℝ := fun e i => e.elim
    let a : Fin 1 → ℝ := fun _ => 1
    let b : Fin 1 → ℝ := fun _ => 2
    (a ⬝ᵥ (((Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))) : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ b)) ^ 2 ≤
      (a ⬝ᵥ ((Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ a)) *
        (b ⬝ᵥ ((Matrix.of fun i j => Real.exp (∑ k ∈ S, J k * (u k i * u k j))) *ᵥ b)) := by
  simpa using
    (fss_parent_reflection_cauchy (S := (∅ : Finset Empty)) (J := fun _ => (0 : ℝ))
      (hJ := by simp) (u := fun _ _ => (0 : ℝ)) (a := fun _ => (1 : ℝ))
      (b := fun _ => (2 : ℝ)))
#check fss_parent_reflection_cauchy
end Coelestis.CriticalPhenomena
