import Coelestis.AdvancedQuantum.KochenSpecker

/-!
# Tests for QA-12 · Kochen–Specker theorem

1. **The definition is not vacuous**: in a one-dimensional space (here `EuclideanSpace ℝ (Fin 1)`)
   the constant assignment `v ≡ 1` is a Kochen–Specker value assignment, since every orthonormal
   basis is a single vector. So `IsKSAssignment` is satisfiable, and the dimension hypothesis of
   `kochen_specker` is doing real work.
2. **The dimension hypothesis can hold**: the theorem applies to `ℝ⁴` and to `ℂ⁵`.
3. **Known answers**: two vectors of the first CEG basis, `(1, 1, 0, 0)` and `(1, −1, 0, 0)`, are
   orthogonal; the normalized CEG vector `(1, 1, 1, 1)/2` has first coordinate `1/2`.
-/

namespace Coelestis.AdvancedQuantum.KochenSpeckerTest

open Coelestis.AdvancedQuantum Module

/-- Test 1: in dimension 1 the constant assignment `1` is a Kochen–Specker value assignment. -/
example : IsKSAssignment ℝ (fun _ : EuclideanSpace ℝ (Fin 1) => 1) := by
  refine ⟨fun _ => le_rfl, fun B _ hcard => ?_⟩
  simp [hcard]

/-- Test 2: real four-dimensional space. -/
example : ¬ ∃ v : EuclideanSpace ℝ (Fin 4) → ℕ, IsKSAssignment ℝ v := fun ⟨v, hv⟩ =>
  kochen_specker (by simp) v hv

/-- Test 2: complex five-dimensional space. -/
example : ¬ ∃ v : EuclideanSpace ℂ (Fin 5) → ℕ, IsKSAssignment ℂ v := fun ⟨v, hv⟩ =>
  kochen_specker (by simp) v hv

/-- Test 3: `cegVec 2 = (1, 1, 0, 0)` and `cegVec 3 = (1, −1, 0, 0)` are orthogonal. -/
example : ∑ l, cegVec 2 l * cegVec 3 l = 0 := by decide

/-- Test 3: the normalized vector `(1, 1, 1, 1)/2` has first coordinate `1/2`. -/
example : cegCoeff 10 0 = 1 / 2 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp [cegCoeff, cegVec, Fin.sum_univ_four]
  norm_num [h4]

end Coelestis.AdvancedQuantum.KochenSpeckerTest
