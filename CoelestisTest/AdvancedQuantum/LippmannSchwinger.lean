import Coelestis.AdvancedQuantum.LippmannSchwinger

/-!
# Tests for QA-08 · Lippmann–Schwinger equation and the Born series

On the one-dimensional complex Banach space `E = ℂ` take the "free resolvent" `G₀ = ½ · id` and
the "potential" `V = id`, so `G₀ V = ½ · id`.

1. **The hypotheses can hold together** with a nonzero kernel: `‖G₀ V‖ ≤ ½ < 1` and `G₀ V ≠ 0`.
2. **Known answers**: the zeroth Born approximation operator is `1`; the first Born approximation
   of `φ` is `(3/2) φ`; the Lippmann–Schwinger solution is `ψ = φ + ψ/2`, i.e. `ψ = 2φ`, and the
   Born series gives exactly that, `∑ₙ 2⁻ⁿ φ = 2φ`.
3. **The theorems applied**: the first Born approximation error `‖2φ − (3/2)φ‖ = ‖φ‖/2` is within
   the bound `‖G₀V‖²/(1 − ‖G₀V‖)‖φ‖ ≤ ‖φ‖/2`.
-/

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

/-- Toy free resolvent `G₀ = ½ · id` on `ℂ`. -/
private noncomputable def G0 : ℂ →L[ℂ] ℂ := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

/-- Toy potential `V = id` on `ℂ`. -/
private noncomputable def V0 : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ

private theorem G0_mul_V0_apply (z : ℂ) : (G0 * V0) z = z / 2 := by
  simp [G0, V0, mul_apply_eq_comp]
  ring

private theorem norm_G0_mul_V0_le : ‖G0 * V0‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun z => ?_
  rw [G0_mul_V0_apply, norm_div]
  simp only [Complex.norm_ofNat]
  exact le_of_eq (by ring)

/-- Non-vacuity: the weak-potential hypothesis holds for this pair. -/
private theorem hWeak_G0_V0 : ‖G0 * V0‖ < 1 := norm_G0_mul_V0_le.trans_lt (by norm_num)

/-- The kernel `G₀ V` is not zero, so the example is not trivial. -/
private theorem G0_mul_V0_ne_zero : G0 * V0 ≠ 0 := by
  intro h
  have := G0_mul_V0_apply 1
  rw [h] at this
  norm_num at this

/-- Known answer: the zeroth Born approximation is the identity. -/
private theorem bornPartialSum_zero : bornPartialSum G0 V0 0 = 1 := by
  simp [bornPartialSum]

/-- Known answer: the first Born approximation is `φ + φ/2 = (3/2) φ`. -/
private theorem bornPartialSum_one_apply (φ : ℂ) : bornPartialSum G0 V0 1 φ = 3 / 2 * φ := by
  simp only [bornPartialSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, add_apply, one_apply_eq_self, G0_mul_V0_apply]
  ring

/-- `ψ = 2φ` solves the Lippmann–Schwinger equation `ψ = φ + G₀ V ψ`. -/
private theorem two_mul_solves (φ : ℂ) : 2 * φ = φ + G0 (V0 (2 * φ)) := by
  have h := G0_mul_V0_apply (2 * φ)
  rw [mul_apply_eq_comp] at h
  rw [h]; ring

/-- Known answer: the Born series gives `∑ₙ 2⁻ⁿ φ = 2φ`. -/
private theorem bornSeries_apply (φ : ℂ) : bornSeries G0 V0 φ = 2 * φ :=
  (lippmannSchwinger_unique G0 V0 hWeak_G0_V0 φ (2 * φ) (two_mul_solves φ)).symm

/-- The first-Born error bound applied: `‖2φ − (3/2)φ‖ ≤ ‖G₀V‖²/(1 − ‖G₀V‖)‖φ‖`. -/
example (φ : ℂ) :
    ‖2 * φ - (φ + G0 (V0 φ))‖ ≤ ‖G0 * V0‖ ^ 2 / (1 - ‖G0 * V0‖) * ‖φ‖ :=
  norm_sub_firstBorn_le G0 V0 hWeak_G0_V0 φ (2 * φ) (two_mul_solves φ)

/-- Here the bound is at most `‖φ‖/2`, which is the exact first-Born error. -/
example : ‖G0 * V0‖ ^ 2 / (1 - ‖G0 * V0‖) ≤ 1 / 2 := by
  have h0 := norm_nonneg (G0 * V0)
  have h1 := norm_G0_mul_V0_le
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Existence and uniqueness for this example. -/
example (φ : ℂ) : ∃! ψ : ℂ, ψ = φ + G0 (V0 ψ) :=
  lippmannSchwinger_existsUnique G0 V0 hWeak_G0_V0 φ

end Coelestis.AdvancedQuantum.Test
