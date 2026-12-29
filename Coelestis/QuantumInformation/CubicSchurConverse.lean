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

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

/-- Coset invariance of a cubic phase is equivalent to the cubic Schur condition when `6 ≠ 0`. -/
theorem cubic_schur_defect_iff {F : Type*} [Field F] (hSix : (6 : F) ≠ 0)
    {ι : Type*} [Fintype ι] {C D : Submodule F (ι → F)} (hCD : C ≤ D) (α : ι → F) :
    (∀ c ∈ C, ∀ u ∈ D, (∑ i, α i * (u i + c i) ^ 3) = ∑ i, α i * (u i) ^ 3) ↔
      ∀ c ∈ C, ∀ u ∈ D, ∀ v ∈ D, (∑ i, α i * c i * u i * v i) = 0 := by
  let Δ (c u : ι → F) : F := ∑ i, (α i * (u i + c i) ^ 3 - α i * u i ^ 3)
  have defect (c u : ι → F) :
      Δ c u = (∑ i, α i * (u i + c i) ^ 3) - ∑ i, α i * u i ^ 3 := by
    unfold Δ
    rw [Finset.sum_sub_distrib]
  constructor
  · intro h c hc u hu v hv
    have hZero (w : ι → F) (hw : w ∈ D) : Δ c w = 0 :=
      (defect c w).trans (sub_eq_zero.mpr (h c hc w hw))
    have hMixed : (6 : F) * (∑ i, α i * c i * u i * v i) =
        Δ c (u + v) - Δ c u - Δ c v + Δ c 0 := by
      rw [Finset.mul_sum]
      unfold Δ
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.zero_apply]
      ring
    rw [hZero (u + v) (D.add_mem hu hv), hZero u hu, hZero v hv, hZero 0 D.zero_mem] at hMixed
    exact (mul_eq_zero.mp (by simpa using hMixed)).resolve_left hSix
  · intro h c hc u hu
    apply sub_eq_zero.mp
    rw [← defect]
    calc
      Δ c u = 3 * (∑ i, α i * c i * u i * u i) +
                  3 * (∑ i, α i * c i * c i * u i) + (∑ i, α i * c i * c i * c i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [h c hc u hu u hu, h c hc c (hCD hc) u hu,
                        h c hc c (hCD hc) c (hCD hc)]; simp

/-- Over `ZMod 3` the phase `u₀³ - u₁³` is invariant under the repetition code, on all vectors. -/
theorem cubic_repetition_invariant (a : ZMod 3) (u : Fin 2 → ZMod 3) :
    (∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (u i + a) ^ 3) =
      ∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (u i) ^ 3 := by
  have cube : ∀ x : ZMod 3, x ^ 3 = x := by decide
  simp only [cube, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The cubic Schur sum of the same phase does not vanish. -/
theorem cubic_repetition_defect_ne_zero :
    (∑ i, (![1, -1] : Fin 2 → ZMod 3) i * (1 : ZMod 3) * (![1, 0] : Fin 2 → ZMod 3) i *
      (![1, 0] : Fin 2 → ZMod 3) i) ≠ 0 := by
  decide

end Coelestis.QuantumInformation
