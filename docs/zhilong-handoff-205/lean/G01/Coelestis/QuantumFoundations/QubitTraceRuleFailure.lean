import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QM-01 · Projection additivity does not force the trace rule in dimension two

On orthogonal projections of a two-level system take the weight
`(p + q + (p - q)³) / 2`, where `p`, `q` are the real parts of the diagonal entries. For a
rank-one projection with Bloch vector `n` this is `(1 + n_z³) / 2`. It is nonnegative, normalized
and additive on mutually orthogonal projections, but no matrix `ρ` represents it as
`Re tr (ρ P)`. Hence the trace form of the Born rule cannot be derived from projection
additivity in dimension two; effects (generalized measurements) or dimension at least three are
needed.

Proof idea: a `2 × 2` idempotent is `0`, `1` or has unit trace. Two orthogonal unit-trace
idempotents add to an idempotent of trace two, which is `1`, so their Bloch `z` components are
opposite and the odd cube cancels. Four rational projections contradict linearity.

Not covered: the positive theorem for effects, and Gleason's theorem.
Catalogue id QM-01.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFoundations

open Matrix

/-- The weight `(p + q + (p - q)³) / 2` of the two real diagonal parts. -/
noncomputable def cubicWeight (P : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((P 0 0).re + (P 1 1).re + ((P 0 0).re - (P 1 1).re) ^ 3) / 2

/-- The weight is normalized. -/
theorem cubicWeight_one : cubicWeight 1 = 1 := by
  norm_num [cubicWeight]

private theorem idempotent_cases {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P) :
    P = 0 ∨ P = 1 ∨ P 0 0 + P 1 1 = 1 := by
  have h00 : P 0 0 * P 0 0 + P 0 1 * P 1 0 = P 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hP 0) 0
  have h01 : P 0 0 * P 0 1 + P 0 1 * P 1 1 = P 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hP 0) 1
  have h10 : P 1 0 * P 0 0 + P 1 1 * P 1 0 = P 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hP 1) 0
  have h11 : P 1 0 * P 0 1 + P 1 1 * P 1 1 = P 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hP 1) 1
  by_cases hTr : P 0 0 + P 1 1 = 1
  · exact Or.inr (Or.inr hTr)
  have hne : P 0 0 + P 1 1 - 1 ≠ 0 := sub_ne_zero.mpr hTr
  have z01 : P 0 1 = 0 := by
    have h : (P 0 0 + P 1 1 - 1) * P 0 1 = 0 := by linear_combination h01
    exact (mul_eq_zero.mp h).resolve_left hne
  have z10 : P 1 0 = 0 := by
    have h : (P 0 0 + P 1 1 - 1) * P 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp h).resolve_left hne
  have a : P 0 0 = 0 ∨ P 0 0 = 1 := by
    have h : P 0 0 * (P 0 0 - 1) = 0 := by linear_combination h00 - P 1 0 * z01
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have d : P 1 1 = 0 ∨ P 1 1 = 1 := by
    have h : P 1 1 * (P 1 1 - 1) = 0 := by linear_combination h11 - P 1 0 * z01
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases a with a | a <;> rcases d with d | d
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, d, z01, z10]
  · exact absurd (by rw [a, d, zero_add]) hTr
  · exact absurd (by rw [a, d, add_zero]) hTr
  · right; left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, d, z01, z10]

/-- The weight is nonnegative on orthogonal projections. -/
theorem cubicWeight_nonneg {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : P.IsHermitian) (hIdem : P * P = P) : 0 ≤ cubicWeight P := by
  have h10 : P 1 0 = star (P 0 1) := (hHerm.apply 1 0).symm
  have i0 : (P 0 0).im = 0 := by
    have h := congrArg Complex.im (hHerm.apply 0 0)
    simp at h
    linarith
  have i1 : (P 1 1).im = 0 := by
    have h := congrArg Complex.im (hHerm.apply 1 1)
    simp at h
    linarith
  have h00 : P 0 0 * P 0 0 + P 0 1 * P 1 0 = P 0 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hIdem 0) 0
  have h11 : P 1 0 * P 0 1 + P 1 1 * P 1 1 = P 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hIdem 1) 1
  rw [h10] at h00 h11
  have r0 := congrArg Complex.re h00
  have r1 := congrArg Complex.re h11
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    i0, i1] at r0 r1
  set p := (P 0 0).re with hp
  set q := (P 1 1).re with hq
  have p0 : 0 ≤ p := by nlinarith [sq_nonneg p, sq_nonneg (P 0 1).re, sq_nonneg (P 0 1).im]
  have q0 : 0 ≤ q := by nlinarith [sq_nonneg q, sq_nonneg (P 0 1).re, sq_nonneg (P 0 1).im]
  have q1 : q ≤ 1 := by
    nlinarith [sq_nonneg (q - 1), sq_nonneg (P 0 1).re, sq_nonneg (P 0 1).im]
  change 0 ≤ (p + q + (p - q) ^ 3) / 2
  rcases le_total q p with h | h
  · have hc : 0 ≤ (p - q) ^ 3 := pow_nonneg (sub_nonneg.mpr h) 3
    linarith
  · have d0 : 0 ≤ q - p := sub_nonneg.mpr h
    have d1 : 0 ≤ 1 - (q - p) := by linarith
    have hc : 0 ≤ (q - p) * (1 - (q - p)) * (1 + (q - p)) :=
      mul_nonneg (mul_nonneg d0 d1) (by linarith)
    have he : (p - q) ^ 3 = (q - p) * (1 - (q - p)) * (1 + (q - p)) - (q - p) := by ring
    rw [he]
    linarith

/-- The weight is additive on mutually orthogonal idempotents. -/
theorem cubicWeight_add {P Q : Matrix (Fin 2) (Fin 2) ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) :
    cubicWeight (P + Q) = cubicWeight P + cubicWeight Q := by
  rcases idempotent_cases hP with rfl | rfl | tP
  · simp [cubicWeight]
  · have hz : Q = 0 := by simpa using hPQ
    subst hz
    simp [cubicWeight]
  rcases idempotent_cases hQ with rfl | rfl | tQ
  · simp [cubicWeight]
  · have hz : P = 0 := by simpa using hPQ
    subst hz
    simp [cubicWeight]
  have hS : (P + Q) * (P + Q) = P + Q := by
    rw [mul_add, add_mul, add_mul, hP, hQ, hPQ, hQP, add_zero, zero_add]
  have tS : (P + Q) 0 0 + (P + Q) 1 1 = 2 := by
    simp only [Matrix.add_apply]
    linear_combination tP + tQ
  have hOne : P + Q = 1 := by
    rcases idempotent_cases hS with h | h | h
    · rw [h] at tS
      norm_num at tS
    · exact h
    · rw [h] at tS
      norm_num at tS
  have e0 : P 0 0 + Q 0 0 = 1 := by simpa using congrFun (congrFun hOne 0) 0
  have e1 : P 1 1 + Q 1 1 = 1 := by simpa using congrFun (congrFun hOne 1) 1
  have r0 : (Q 0 0).re = 1 - (P 0 0).re := by
    have h := congrArg Complex.re e0
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have r1 : (Q 1 1).re = 1 - (P 1 1).re := by
    have h := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have t : (P 1 1).re = 1 - (P 0 0).re := by
    have h := congrArg Complex.re tP
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  rw [hOne, cubicWeight_one]
  simp only [cubicWeight, r0, r1, t]
  ring

/-- No matrix represents the weight by the trace rule on orthogonal projections. -/
theorem cubicWeight_not_trace_rule :
    ¬ ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      P.IsHermitian → P * P = P → cubicWeight P = (ρ * P).trace.re := by
  rintro ⟨ρ, h⟩
  have hA := h !![4 / 5, 2 / 5; 2 / 5, 1 / 5]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  have hB := h !![4 / 5, -(2 / 5); -(2 / 5), 1 / 5]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two])
  have hC := h !![1, 0; 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hD := h !![0, 0; 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  norm_num [cubicWeight, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] at hA hB hC hD
  linarith

end Coelestis.QuantumFoundations
