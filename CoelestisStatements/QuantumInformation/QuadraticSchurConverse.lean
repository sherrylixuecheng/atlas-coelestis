import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# QI-102 · Quadratic converse to the Schur-defect coset criterion

For a pair of finite linear codes C contained in D, consider a quadratic
coordinate phase with diagonal weights α. Over a field of characteristic
different from two, invariance under translating D by C is equivalent to
vanishing of its weighted bilinear form on C × D. Necessity follows by
evaluating at zero and polarizing. This is the degree-two converse in
the usual finite-vector model.
-/

namespace Coelestis.QuantumInformation

/-- The diagonal quadratic phase is coset invariant exactly when the Schur pairing vanishes. -/
theorem quadratic_schur_defect_iff {F : Type*} [Field F] (hTwo : (2 : F) ≠ 0)
    {ι : Type*} [Fintype ι] {C D : Submodule F (ι → F)} (hCD : C ≤ D) (α : ι → F) :
    (∀ c ∈ C, ∀ u ∈ D, (∑ i, α i * (u i + c i) ^ 2) = ∑ i, α i * (u i) ^ 2) ↔
      ∀ c ∈ C, ∀ u ∈ D, (∑ i, α i * c i * u i) = 0 := by
  sorry

end Coelestis.QuantumInformation
