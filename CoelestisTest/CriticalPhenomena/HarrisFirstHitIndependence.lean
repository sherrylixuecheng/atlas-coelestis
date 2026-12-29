import Coelestis.CriticalPhenomena.HarrisFirstHitIndependence

/-! The edge from a reachable start vertex into the target lies in the coordinate block.
An edge lying entirely on the barrier is excluded from the block. -/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set

namespace Coelestis.CriticalPhenomena

example : horizGridEdge 0 0 ∈ harrisFirstHitBondBlock univ {((1 : ℤ), (0 : ℤ))}
    {((0 : ℤ), (0 : ℤ))} {((0 : ℤ), (0 : ℤ))} := by
  have hu : ((1 : ℤ), (0 : ℤ)) ∈ (univ \ ({(0, 0)} : Set (ℤ × ℤ))) := by simp
  have hStart : ((1 : ℤ), (0 : ℤ)) ∈ ({(1, 0)} ∩ (univ \ {(0, 0)}) : Set (ℤ × ℤ)) :=
    ⟨rfl, hu⟩
  exact Or.inr ⟨⟨(1, 0), Sym2.mem_mk_right _ _, hu, (1, 0), hStart, ⟨Walk.nil⟩⟩,
    ⟨(0, 0), Sym2.mem_mk_left _ _, mem_univ _, rfl⟩⟩

example : horizGridEdge 0 0 ∉ harrisFirstHitBondBlock univ {((2 : ℤ), (0 : ℤ))}
    ({(0, 0), (1, 0)} : Set (ℤ × ℤ)) {(0, 0)} := by
  have hx (x : ℤ × ℤ) (hm : x ∈ (horizGridEdge 0 0).val) :
      x ∈ ({(0, 0), (1, 0)} : Set (ℤ × ℤ)) := by
    rcases Sym2.mem_iff.mp hm with rfl | rfl <;> simp
  intro h
  rcases h with h | ⟨⟨x, he, hx'⟩, _⟩
  · have he : (0, 0) ∈ (horizGridEdge 0 0).val := Sym2.mem_mk_left _ _
    exact (h (0, 0) he).1.2 (hx (0, 0) he)
  · exact hx'.1.2 (hx x he)

end Coelestis.CriticalPhenomena
