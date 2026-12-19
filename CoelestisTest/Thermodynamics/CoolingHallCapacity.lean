import Coelestis.Thermodynamics.CoolingHallCapacity

namespace Coelestis.Thermodynamics

private def allowed (i : Fin 3) : Finset (Fin 3) :=
  if i = 2 then {1, 2} else {0}

example : (Finset.univ.biUnion allowed).card = 3 := by decide

example : ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ i, f i ∈ allowed i := by
  intro hf
  have h := (cooling_distinct_ground_assignment_iff allowed).mp hf ({0, 1} : Finset (Fin 3))
  exact (by decide : ¬ (({0, 1} : Finset (Fin 3)).card ≤
    (({0, 1} : Finset (Fin 3)).biUnion allowed).card)) h

example : ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ i, f i ∈ ({i} : Finset (Fin 3)) :=
  ⟨id, fun _ _ h => h, fun i => by simp⟩

end Coelestis.Thermodynamics
