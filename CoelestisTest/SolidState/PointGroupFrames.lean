import Coelestis.SolidState.PointGroupFrames

/-!
# SS-12 · End-to-end checks on all 32 realizations
The original hypotheses hold on every representative. The unique output must
be its own index, including when two groups have the same order.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

example (j : Fin 32) :
    ∃! k : Fin 32, CpgConj (cpgRealSet j) (cpgRealSet k) :=
  cpg_classification _ (cpgRealSet_finite j) (cpgRealSet_one j) (cpgRealSet_mul j)
    (cpgRealSet_orthogonal j) (cpgRealSet_preservesLattice j)

example (j k : Fin 32) (h : CpgConj (cpgRealSet j) (cpgRealSet k)) : k = j := by
  have hj : CpgConj (cpgRealSet j) (cpgRealSet j) :=
    ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], by simp⟩
  exact (cpg_classification _ (cpgRealSet_finite j) (cpgRealSet_one j) (cpgRealSet_mul j)
    (cpgRealSet_orthogonal j) (cpgRealSet_preservesLattice j)).unique h hj

-- Known answer: the eleven proper rotation groups 1, 2, 222, 4, 422, 3, 32, 6, 622, 23, 432
-- have orders 1, 2, 4, 4, 8, 3, 6, 6, 12, 12, 24; exactly 3, 32, 6, 622 use the hexagonal basis.
example : ∀ i : Fin 11,
    cpgOrder (cpgRotationIndex i) = (![1, 2, 4, 4, 8, 3, 6, 6, 12, 12, 24] : Fin 11 → ℕ) i ∧
      cpgIsHex (cpgRotationIndex i) =
        (![false, false, false, false, false, true, true, true, true, false, false] :
          Fin 11 → Bool) i := by
  decide

-- D₆ and the tetrahedral rotation group both have twelve elements.
example : cpgOrder (cpgRotationIndex 8) = 12 ∧ cpgOrder (cpgRotationIndex 9) = 12 ∧
    ¬ CpgConj (cpgRealSet (cpgRotationIndex 8)) (cpgRealSet (cpgRotationIndex 9)) := by
  refine ⟨by decide,by decide,?_⟩
  intro h
  have hj : CpgConj (cpgRealSet (cpgRotationIndex 8)) (cpgRealSet (cpgRotationIndex 8)) :=
    ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], by simp⟩
  exact (by decide : cpgRotationIndex 8 ≠ cpgRotationIndex 9)
    (cpg_classification_unique _ hj h)

end Coelestis.SolidState
