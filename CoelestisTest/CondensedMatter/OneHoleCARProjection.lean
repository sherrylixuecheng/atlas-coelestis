import Coelestis.CondensedMatter.OneHoleCARProjection

open Coelestis.CondensedMatter QM.ManyBody

private def siteOf (a : Fin 6) : Fin 3 :=
  ⟨a.val / 2, by omega⟩

private theorem siteOf_order (a b : Fin 6) (hab : siteOf a < siteOf b) : a < b := by
  change a.val / 2 < b.val / 2 at hab
  change a.val < b.val
  omega

private def source : Finset (Fin 6) := {2, 5}

private theorem source_one_hole : OneHoleCAROccupation siteOf 0 source := by
  unfold OneHoleCAROccupation Set.InjOn
  decide

-- An occupied mode at site 1 hops into the hole at site 0.
example :
    ((-1 : ℂ) ^ (siteOf 2).val * (-1 : ℂ) ^ (0 : Fin 3).val) *
      (oneHoleCARProjector siteOf * (cre 0 * ann 2) * oneHoleCARProjector siteOf : FockOp 6)
        {0, 5} source = -1 := by
  have h := oneHoleCAR_projected_hop_entry siteOf siteOf_order 0 source {0, 5} 0 2
    source_one_hole (by decide)
  rw [if_pos (show (2 : Fin 6) ∈ source ∧ siteOf 0 = 0 ∧
    ({0, 5} : Finset (Fin 6)) = insert 0 (source.erase 2) by decide)] at h
  exact h

-- A hop into the other spin orbital of occupied site 2 is projected out.
example :
    ((-1 : ℂ) ^ (siteOf 2).val * (-1 : ℂ) ^ (0 : Fin 3).val) *
      (oneHoleCARProjector siteOf * (cre 4 * ann 2) * oneHoleCARProjector siteOf : FockOp 6)
        {4, 5} source = 0 := by
  have h := oneHoleCAR_projected_hop_entry siteOf siteOf_order 0 source {4, 5} 4 2
    source_one_hole (by decide)
  rw [if_neg (show ¬ ((2 : Fin 6) ∈ source ∧ siteOf 4 = 0 ∧
    ({4, 5} : Finset (Fin 6)) = insert 4 (source.erase 2)) by decide)] at h
  exact h
