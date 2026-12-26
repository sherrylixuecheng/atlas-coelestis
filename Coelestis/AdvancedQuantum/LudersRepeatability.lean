import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# QA-09 · Repeatability of a Lüders update characterizes projections

Setting: a finite-dimensional effect `E = M²` with `M` Hermitian and `1 - M²` positive
semidefinite. The unnormalized Lüders posterior of `ρ` is `M ρ M`. Repeating the effect has
weight `tr(E M ρ M)`; the first occurrence has weight `tr(E ρ)`.

`luders_repeat_certain_iff`: the repeated outcome is certain for every positive `ρ` if and only if
`E² = E`. The unsharp effect `E = 1/4` in the tests repeats with conditional probability `1/4`.

Proof idea: the difference of the two weights is `tr((E - E²) ρ)`. Taking `ρ = 1` and using that
`E - E² = M (1 - M²) M` is positive semidefinite, trace zero forces it to vanish.

Catalogue id QA-09. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

/-- The weight of repeating the effect `M²` after its Lüders update is the trace of `M⁴ ρ`. -/
theorem luders_repeat_weight {n : Type*} [Fintype n] (M ρ : Matrix n n ℂ) :
    trace (M * M * (M * ρ * M)) = trace (M * M * (M * M) * ρ) := by
  have h : M * M * (M * ρ * M) = M * M * M * ρ * M := by simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **QA-09 · Certain repeatability in every state is equivalent to sharpness.** -/
theorem luders_repeat_certain_iff {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hHerm : Mᴴ = M) (hEffect : (1 - M * M).PosSemidef) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → trace (M * M * (M * ρ * M)) = trace (M * M * ρ)) ↔
      M * M * (M * M) = M * M := by
  constructor
  · intro hRepeat
    have hOne := hRepeat 1 PosSemidef.one
    rw [luders_repeat_weight, Matrix.mul_one, Matrix.mul_one] at hOne
    have hPos : (M * M - M * M * (M * M)).PosSemidef := by
      have h := hEffect.mul_mul_conjTranspose_same M
      rw [hHerm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] at h
      simpa only [Matrix.mul_assoc] using h
    have hTrace : trace (M * M - M * M * (M * M)) = 0 := by
      rw [trace_sub, hOne, sub_self]
    exact (sub_eq_zero.1 (hPos.trace_eq_zero_iff.1 hTrace)).symm
  · intro hSharp ρ _
    rw [luders_repeat_weight, hSharp]

end Coelestis.AdvancedQuantum
