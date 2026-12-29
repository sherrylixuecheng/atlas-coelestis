import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# PP-12 · Cubic trace of one Standard Model generation on `su(3) ⊕ su(2) ⊕ u(1)`

The perturbative gauge anomaly polynomial of left-handed fermions is `tr X³` for the action of a
Lie-algebra element `X`. For one generation with multiplets `(3,2)_q`, `(3̄,1)_u`, `(3̄,1)_d`,
`(1,2)_l`, `(1,1)_e` and `X = (A, B, 1)`, `tr A = tr B = 0`,
`tr X³ = 3 tr A² (2q + u + d) + 3 tr B² (3q + l) + (6q³ + 3u³ + 3d³ + 2l³ + e³)`.
The pure `SU(3)³` and `SU(2)³` parts cancel identically. The trace vanishes for all traceless
`A`, `B` if and only if the three charge conditions hold.

Assumptions: the identification of the triangle anomaly with `tr X³` is an input. The mixed
gravitational condition `tr X = 0` and the global `SU(2)` anomaly are separate conditions.

Proof sketch: `A ⊗ 1` and `1 ⊗ B` commute, so the cube expands binomially; traces of Kronecker
products factor; `tr B³ = 0` for traceless `2 × 2` matrices.

Catalogue id: PP-12. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open Matrix

open scoped Kronecker

/-- `tr X³` over the fifteen left-handed Weyl fields of one generation. -/
def smGaugeCubicTrace (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (q u d l e : ℂ) : ℂ :=
  trace ((A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ B +
      q • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ)) ^ 3) +
    trace ((-Aᵀ + u • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ 3) +
    trace ((-Aᵀ + d • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ^ 3) +
    trace ((B + l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 3) + e ^ 3

private theorem sm_trace_add_cube {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) :
    trace ((X + Y) ^ 3) = trace (X ^ 3) + 3 * trace (X * X * Y) +
      3 * trace (X * Y * Y) + trace (Y ^ 3) := by
  have h₁ := Matrix.trace_mul_cycle X Y X
  have h₂ := (Matrix.trace_mul_cycle Y X X).trans h₁
  have h₃ := Matrix.trace_mul_cycle Y Y X
  have h₄ := (Matrix.trace_mul_cycle Y X Y).trans h₃
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, Matrix.trace_add, h₁, h₂, h₃, h₄]
  ring

private theorem sm_trace_scalar_shift {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (q : ℂ) :
    trace ((X + q • 1) ^ 3) = trace (X ^ 3) + 3 * q * trace (X * X) +
      3 * q ^ 2 * trace X + (Fintype.card n : ℂ) * q ^ 3 := by
  rw [sm_trace_add_cube]
  simp only [pow_succ, pow_zero, one_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

/-- Decomposition of the generation's cubic trace into its three charge conditions. -/
theorem sm_gauge_cubic_trace (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : trace A = 0) (hB : trace B = 0) (q u d l e : ℂ) :
    smGaugeCubicTrace A B q u d l e =
      3 * trace (A * A) * (2 * q + u + d) + 3 * trace (B * B) * (3 * q + l) +
        (6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3) := by
  let U := A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let V := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ B
  have hTraceUV : trace (U + V) = 0 := by
    simp [U, V, Matrix.trace_add, Matrix.trace_kronecker, hA, hB]
  have hSquareUV : trace ((U + V) * (U + V)) = 2 * trace (A * A) + 3 * trace (B * B) := by
    simp only [add_mul, mul_add, Matrix.trace_add, U, V, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      hA, hB, zero_mul, add_zero, zero_add]
    ring
  have hCubeUV : trace ((U + V) ^ 3) = 2 * trace (A ^ 3) + 3 * trace (B ^ 3) := by
    rw [sm_trace_add_cube]
    simp only [pow_succ, pow_zero, one_mul, U, V, ← Matrix.mul_kronecker_mul,
      mul_one, one_mul, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      hA, hB, mul_zero, zero_mul, add_zero]
    ring
  have hNeg : trace (-Aᵀ) = 0 := by simp [Matrix.trace_transpose, hA]
  have hNegSq : trace ((-Aᵀ) * (-Aᵀ)) = trace (A * A) := by
    rw [neg_mul_neg, ← Matrix.transpose_mul, Matrix.trace_transpose]
  have hNegCube : trace ((-Aᵀ) ^ 3) = -trace (A ^ 3) := by
    rw [(by decide : Odd 3).neg_pow, ← Matrix.transpose_pow, Matrix.trace_neg, Matrix.trace_transpose]
  have hCubeB : trace (B ^ 3) = 0 := by
    have hDiag : B 1 1 = -B 0 0 := by
      rw [Matrix.trace_fin_two] at hB
      linear_combination hB
    simp [pow_succ, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hDiag]
    ring
  unfold smGaugeCubicTrace
  change trace ((U + V + q • 1) ^ 3) + trace ((-Aᵀ + u • 1) ^ 3) +
    trace ((-Aᵀ + d • 1) ^ 3) + trace ((B + l • 1) ^ 3) + e ^ 3 = _
  simp only [sm_trace_scalar_shift, hTraceUV, hSquareUV, hCubeUV, hNeg, hNegSq, hNegCube,
    hCubeB, hB, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The perturbative cubic trace vanishes identically iff the three charge conditions hold. -/
theorem sm_gauge_cubic_trace_eq_zero_iff (q u d l e : ℂ) :
    (∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), trace A = 0 → trace B = 0 →
        smGaugeCubicTrace A B q u d l e = 0) ↔
      2 * q + u + d = 0 ∧ 3 * q + l = 0 ∧
        6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0 := by
  constructor
  · intro h
    have hConst : 6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0 := by
      have h₀ := h 0 0 (by simp) (by simp)
      simpa [sm_gauge_cubic_trace] using h₀
    let A : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    have hA : trace A = 0 := by norm_num [A, Matrix.trace_fin_three, Fin.sum_univ_three]
    have hB : trace B = 0 := by norm_num [B, Matrix.trace_fin_two]
    have hA₂ : trace (A * A) = 2 := by
      norm_num [A, Matrix.diagonal_mul_diagonal, Matrix.trace_fin_three, Fin.sum_univ_three]
    have hB₂ : trace (B * B) = 2 := by
      norm_num [B, Matrix.diagonal_mul_diagonal, Matrix.trace_fin_two]
    have hu := h A 0 hA (by simp)
    have hl := h 0 B (by simp) hB
    rw [sm_gauge_cubic_trace _ _ hA (by simp), hA₂, hConst] at hu
    rw [sm_gauge_cubic_trace _ _ (by simp) hB, hB₂, hConst] at hl
    simp only [zero_mul, Matrix.trace_zero, mul_zero, add_zero, zero_add] at hu hl
    refine ⟨?_, ?_, hConst⟩
    · linear_combination hu / 6
    · linear_combination hl / 6
  · rintro ⟨hQ, hL, hConst⟩ A B hA hB
    rw [sm_gauge_cubic_trace A B hA hB, hQ, hL, hConst]
    simp

end Coelestis.ParticlePhysics
