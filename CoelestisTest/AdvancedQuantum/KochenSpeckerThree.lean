import Coelestis.AdvancedQuantum.KochenSpeckerThree

/-!
# Tests for QA-12.9, QA-12.10 · Kochen–Specker theorem in dimension 3

1. **The hypotheses can hold**: the theorems apply to `ℝ³` and `ℂ³` (dimension exactly 3), and
   QA-12.10 to `ℂ⁷`.
2. **Known answer**: in `ℝ³` the constant assignment `v ≡ 1` is not a Kochen–Specker assignment,
   checked directly on the standard basis (value sum 3, not 1), without the theorem. Together with
   the one-dimensional witness `v ≡ 1` in `CoelestisTest/AdvancedQuantum/KochenSpecker.lean`, this
   shows the dimension hypothesis is doing real work.
-/

namespace Coelestis.AdvancedQuantum.KochenSpeckerThreeTest

open Coelestis.AdvancedQuantum Module

/-- Test 1: real three-dimensional space. -/
example : ¬ ∃ v : EuclideanSpace ℝ (Fin 3) → ℕ, IsKSAssignment ℝ v := fun ⟨v, hv⟩ =>
  kochen_specker_three (by simp) v hv

/-- Test 1: complex three-dimensional space. -/
example : ¬ ∃ v : EuclideanSpace ℂ (Fin 3) → ℕ, IsKSAssignment ℂ v := fun ⟨v, hv⟩ =>
  kochen_specker_three (by simp) v hv

/-- Test 1: QA-12.10 in complex seven-dimensional space. -/
example : ¬ ∃ v : EuclideanSpace ℂ (Fin 7) → ℕ, IsKSAssignment ℂ v := fun ⟨v, hv⟩ =>
  kochen_specker_of_three_le (by simp) v hv

/-- Test 2: on the standard basis of `ℝ³` the constant assignment `1` sums to 3. -/
example : ¬ IsKSAssignment ℝ (fun _ : EuclideanSpace ℝ (Fin 3) => 1) := by
  intro hv
  have h := hv.sum_eq_one (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal (by simp)
  simp at h

end Coelestis.AdvancedQuantum.KochenSpeckerThreeTest
