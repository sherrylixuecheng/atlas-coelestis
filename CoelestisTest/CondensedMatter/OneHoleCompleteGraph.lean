import Coelestis.CondensedMatter.OneHoleCompleteGraph

open Coelestis.CondensedMatter

private def state (down : Fin 3) (hd : down ≠ 0) :
    OneHoleDownSector (ι := Fin 3) 1 :=
  ⟨0, ⟨fun j => decide (j.val = down), by
    let pair : {j : Fin 3 // j ≠ 0} ≃ Fin 2 :=
      (finSuccAboveEquiv (0 : Fin 3)).symm
    change (∑ j : {j : Fin 3 // j ≠ 0}, if decide (j.val = down) = true then 1 else 0) = 1
    rw [← pair.symm.sum_comp, Fin.sum_univ_two]
    have h : down = 1 ∨ down = 2 := by fin_cases down <;> simp_all
    obtain h | h := h <;> subst down <;> dsimp [pair] <;> decide⟩⟩

private def triangleWeight (a b : Fin 3) : ℝ := if a = b then 0 else 1

example : Relation.ReflTransGen
    (fun a b : OneHoleDownSector (ι := Fin 3) 1 =>
      0 < triangleWeight a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val)
    (state 1 (by decide)) (state 2 (by decide)) :=
  oneHole_complete_graph_sector_connected triangleWeight
    (fun _ _ h => by simp [triangleWeight, h]) 1 _ _
