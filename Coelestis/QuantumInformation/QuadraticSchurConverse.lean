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
  have hExpand (c u : ι → F) : (∑ i, α i * (u i + c i) ^ 2) =
      (∑ i, α i * (u i) ^ 2) + 2 * (∑ i, α i * c i * u i) + ∑ i, α i * (c i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  constructor
  · intro h c hc u hu
    have hzero : (∑ i, α i * (c i) ^ 2) = 0 := by
      simpa using h c hc 0 D.zero_mem
    have hvan := h c hc u hu
    rw [hExpand, hzero, add_zero] at hvan
    have hz := add_left_cancel (hvan.trans (add_zero _).symm)
    exact (mul_eq_zero.mp hz).resolve_left hTwo
  · intro h c hc u hu
    have hzero : (∑ i, α i * (c i) ^ 2) = 0 := by
      simpa [pow_two, mul_assoc] using h c hc c (hCD hc)
    rw [hExpand, h c hc u hu, hzero, mul_zero, add_zero, add_zero]

end Coelestis.QuantumInformation
