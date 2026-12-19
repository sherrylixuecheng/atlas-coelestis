import Coelestis.CriticalPhenomena.IsingCurrentReachability

open Coelestis.CriticalPhenomena

example : ∃ P : Set Unit, P ⊆ Set.univ ∧ ∀ v : Bool,
    isingCurrentParity (fun _ => Set.univ) P v = currentEnds false true v := by
  apply current_connection_boundary
  exact Relation.ReflTransGen.single ⟨by decide, (), Set.mem_univ _, fun v => by cases v <;> simp⟩

example (v : Bool) : currentEnds true true v = 0 := by
  cases v <;> decide
