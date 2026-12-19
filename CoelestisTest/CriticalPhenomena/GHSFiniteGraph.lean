import Coelestis.CriticalPhenomena.GHSFiniteGraph

set_option autoImplicit false
open Filter Topology
namespace Coelestis.CriticalPhenomena

variable {V : Type*} [Fintype V] [DecidableEq V]

example (J : Fin 3 → Fin 3 → ℝ) (hJ : ∀ i j, 0 ≤ J i j) :
    ghsThird (ghsLogWeight J (fun _ => 1)) (ghsField (fun _ => 0)) 0
      (fun s => ghsSpin (s 0)) (fun s => ghsSpin (s 1)) (fun s => ghsSpin (s 2)) ≤ 0 :=
  ghs_three_sites J _ hJ (fun _ => zero_le_one) 0 1 2

example : ConcaveOn ℝ (Set.Ici 0) (fun t =>
    ghsMean (ghsLogWeight (fun i j : Fin 3 => if i < j then 1 else 0)
      (fun _ => 0)) (ghsField (fun _ => 1)) t (ghsField (fun _ => 1))) :=
  ghs_magnetization_concave _ _ _ _ (fun i j => by split <;> norm_num)
    (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => zero_le_one)

end Coelestis.CriticalPhenomena
