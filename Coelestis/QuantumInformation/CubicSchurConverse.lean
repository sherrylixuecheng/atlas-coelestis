import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# QI-54 · Cubic converse to the Schur-defect criterion, and its failure in characteristic three

For linear codes `C ≤ D` over a field with `6 ≠ 0`, the cubic diagonal phase `Σ αᵢ uᵢ³` is
invariant under translation of `D` by `C` exactly when `Σ αᵢ cᵢ uᵢ vᵢ = 0` for `c ∈ C` and
`u, v ∈ D`. Necessity is a second difference of the invariance defect. Over `ZMod 3` cubing is
additive, so invariance no longer implies the vanishing condition; a length-two example is given.

The converse in every degree `d` with `d!` cancellable is in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Coset invariance of a cubic phase is equivalent to the cubic Schur condition when `6 ≠ 0`. -/
theorem cubic_schur_defect_iff {F : Type*} [Field F] (hSix : (6 : F) ≠ 0)
    {ι : Type*} [Fintype ι] {C D : Submodule F (ι → F)} (hCD : C ≤ D) (α : ι → F) :
    (∀ c ∈ C, ∀ u ∈ D, (∑ i, α i * (u i + c i) ^ 3) = ∑ i, α i * (u i) ^ 3) ↔
      ∀ c ∈ C, ∀ u ∈ D, ∀ v ∈ D, (∑ i, α i * c i * u i * v i) = 0 := by
  constructor
  · intro h c hc u hu v hv
    have hSum := h c hc (u + v) (D.add_mem hu hv)
    have hLeft := h c hc u hu
    have hRight := h c hc v hv
    have hZero := h c hc 0 D.zero_mem
    have hPolar : 6 * (∑ i, α i * c i * u i * v i) =
        ((∑ i, α i * ((u + v) i + c i) ^ 3) - ∑ i, α i * ((u + v) i) ^ 3) -
          ((∑ i, α i * (u i + c i) ^ 3) - ∑ i, α i * (u i) ^ 3) -
          ((∑ i, α i * (v i + c i) ^ 3) - ∑ i, α i * (v i) ^ 3) +
          ((∑ i, α i * ((0 : ι → F) i + c i) ^ 3) - ∑ i, α i * ((0 : ι → F) i) ^ 3) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.zero_apply]
      ring
    rw [hSum, hLeft, hRight, hZero, sub_self, sub_self, sub_self, sub_self, sub_zero, sub_zero,
      add_zero] at hPolar
    exact (mul_eq_zero.mp hPolar).resolve_left hSix
  · intro h c hc u hu
    have hExpand : (∑ i, α i * (u i + c i) ^ 3) = (∑ i, α i * (u i) ^ 3) +
        (3 * (∑ i, α i * c i * u i * u i) + 3 * (∑ i, α i * c i * c i * u i) +
          ∑ i, α i * c i * c i * c i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hExpand, h c hc u hu u hu, h c hc c (hCD hc) u hu, h c hc c (hCD hc) c (hCD hc)]
    ring

/-- Over `ZMod 3` the phase `u₀³ - u₁³` is invariant under the repetition code, on all vectors. -/
theorem cubic_repetition_invariant (a : ZMod 3) (u : Fin 2 → ZMod 3) :
    (∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (u i + a) ^ 3) =
      ∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (u i) ^ 3 := by
  have hScalar : ∀ a x y : ZMod 3,
      1 * (x + a) ^ 3 + -1 * (y + a) ^ 3 = 1 * x ^ 3 + -1 * y ^ 3 := by decide
  simpa [Fin.sum_univ_two] using hScalar a (u 0) (u 1)

/-- The cubic Schur sum of the same phase does not vanish. -/
theorem cubic_repetition_defect_ne_zero :
    (∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (1 : ZMod 3) * (![1, 0] : Fin 2 → ZMod 3) i *
      (![1, 0] : Fin 2 → ZMod 3) i) ≠ 0 := by
  decide

end Coelestis.QuantumInformation
