import Coelestis.CriticalPhenomena.HarrisArmBound

/-! CP-17 · Boundary case of the box exhaustion, exact self-dual checks and exterior arms. -/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open MeasureTheory SimpleGraph Combinatorics.Grid

example : unitInterval.symm harrisHalf = harrisHalf := by
  apply Subtype.ext
  change 1 - (1 / 2 : ℝ) = 1 / 2
  norm_num

example : harrisBoxHit 0 = gridGraphZ2.bondInfClusterEvent (0, 0) := by
  ext ω
  constructor
  · rintro ⟨⟨x,y⟩, hx, hy, hv⟩
    change x.natAbs ≤ 0 at hx
    change y.natAbs ≤ 0 at hy
    have ex : x = 0 := by omega
    have ey : y = 0 := by omega
    subst x
    subst y
    exact hv
  · intro h
    exact ⟨(0, 0), le_rfl, le_rfl, h⟩

-- The symmetry and cover requirements alone do not imply geometric exclusion.
example : harrisJoint (fun _ => Set.univ) = Set.univ := by
  simp [harrisJoint]

example (n : ℕ) :
    harrisBoxHit n ⊆ ⋃ _i : Fin 4, (Set.univ : Set HarrisConfig) := by
  intro ω _
  exact Set.mem_iUnion.mpr ⟨0, Set.mem_univ ω⟩

-- Known answers for the exterior arm directions: the quarter-turn cycles them.
example : harrisDir 0 = (1, 0) := rfl

example : gridRotate90Iso (harrisDir 3) = harrisDir 0 := by simp [harrisDir]

-- Witness: the origin exits the box `[-0, 0]²` to the right through `(1, 0)`.
example : (((0, 0), (1, 0)) : (ℤ × ℤ) × (ℤ × ℤ)) ∈ harrisExitSet 0 (harrisDir 0) := by
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℤ).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0
    decide
  · show ¬ ((1 : ℤ).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0)
    decide
  · rfl

-- With every bond open, the right arm of the unit box occurs.
example : (fun _ => true : HarrisConfig) ∈ harrisArm 0 0 := by
  refine (mem_harrisArmDir 0 (harrisDir 0) _).mpr ⟨((0, 0), (1, 0)), ⟨?_, ?_, rfl⟩, ?_, ?_⟩
  · show (0 : ℤ).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0
    decide
  · show ¬ ((1 : ℤ).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0)
    decide
  · rw [SimpleGraph.bondOpenGraph_true]
    show ((0 : ℤ) - 1).natAbs + ((0 : ℤ) - 0).natAbs = 1
    decide
  · -- the ray `{(k, 0) : k ≥ 1}` lies in the exterior cluster of `(1, 0)`
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((k : ℤ) + 1, (0 : ℤ)))
      (fun a b h ↦ by simpa using h) fun k ↦ ?_
    induction k with
    | zero => exact SimpleGraph.Reachable.refl ((1, 0) : ℤ × ℤ)
    | succ k ih =>
      refine SimpleGraph.Reachable.trans ih (SimpleGraph.Adj.reachable ?_)
      refine (harrisExtOpen_adj 0 _ _ _).mpr ⟨?_, ?_, ?_⟩
      · rw [SimpleGraph.bondOpenGraph_true]
        show (((k : ℤ) + 1) - ((((k + 1 : ℕ) : ℤ)) + 1)).natAbs + ((0 : ℤ) - 0).natAbs = 1
        omega
      · show ¬ (((k : ℤ) + 1).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0)
        omega
      · show ¬ ((((k + 1 : ℕ) : ℤ) + 1).natAbs ≤ 0 ∧ (0 : ℤ).natAbs ≤ 0)
        omega

end Coelestis.CriticalPhenomena
