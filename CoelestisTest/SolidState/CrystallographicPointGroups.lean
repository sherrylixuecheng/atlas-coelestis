import Coelestis.SolidState.CrystallographicPointGroups

/-!
# Tests for SS-12 · The 32 crystallographic point groups

1. **The hypotheses can hold together** (non-vacuity of `cpg_classification`): the realization
   of `m-3m` is a finite set of orthogonal matrices containing `1`, closed under multiplication
   and preserving a lattice; it is `O(3)`-conjugate to itself through `P = 1`.
2. **Known answers**: the symbols and orders of `-1`, `m-3m` and `6/mmm`; the two elements of
   `-1`; the realization of `m-3m` has 48 elements and that of `6/mmm` has 24; the order-8
   classes `4mm` and `-42m` are not conjugate in `GL(3, ℝ)`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState.Test

open Coelestis.SolidState

/-- Non-vacuity: `m-3m` satisfies every hypothesis of the classification. -/
example : (cpgRealSet 31).Finite ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ cpgRealSet 31 ∧
    (∀ R ∈ cpgRealSet 31, ∀ S ∈ cpgRealSet 31, R * S ∈ cpgRealSet 31) ∧
    (∀ R ∈ cpgRealSet 31, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) ∧
    CpgPreservesLattice (cpgRealSet 31) :=
  ⟨cpgRealSet_finite 31, cpgRealSet_one 31, cpgRealSet_mul 31, cpgRealSet_orthogonal 31,
    cpgRealSet_preservesLattice 31⟩

/-- Every representative is conjugate to itself (through `P = 1`). -/
example (k : Fin 32) : CpgConj (cpgRealSet k) (cpgRealSet k) := by
  refine ⟨1, by simp [Matrix.mem_orthogonalGroup_iff'], ?_⟩
  simp [Set.image_id']

/-- Symbols in International Tables order. -/
example : cpgSymbol 1 = "-1" ∧ cpgSymbol 26 = "6/mmm" ∧ cpgSymbol 31 = "m-3m" :=
  ⟨rfl, rfl, rfl⟩

/-- The class `-1` consists of the identity and the inversion. -/
example : cpgElems 1 = [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![-1, 0, 0; 0, -1, 0; 0, 0, -1]] := by
  rfl

/-- `m-3m` has 48 elements and `6/mmm` has 24. -/
example : (cpgRealFinset 31).card = 48 ∧ (cpgRealFinset 26).card = 24 :=
  ⟨cpgRealFinset_card 31, cpgRealFinset_card 26⟩

/-- The rotation `C₄` about `z` lies in `4mm`. -/
example : (!![0, -1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) ∈ cpgElems 12 :=
  (cpgMemB_iff _ _).mp (by decide +kernel)

/-- `4mm` and `-42m` (both of order 8) are not conjugate in `GL(3, ℝ)`. -/
example (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : IsUnit P.det) :
    cpgRealFinset 13 ≠ (cpgRealFinset 12).image fun R => P * R * P⁻¹ :=
  cpg_not_conj (by decide) P hP

end Coelestis.SolidState.Test
