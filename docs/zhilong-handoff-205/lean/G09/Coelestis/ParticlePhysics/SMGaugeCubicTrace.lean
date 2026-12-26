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

Catalogue id: PP-12. Draft author: Claude Opus 5.6. Unbuilt.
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

private theorem cube_add_of_commuting {R : Type*} [Ring R] (x y : R) (hComm : y * x = x * y) :
    (x + y) ^ 3 = x * x * x + (3 : ℤ) • (x * x * y) + (3 : ℤ) • (x * y * y) + y * y * y := by
  have hXYX : x * y * x = x * x * y := by rw [mul_assoc, hComm, ← mul_assoc]
  have hYXX : y * x * x = x * x * y := by rw [hComm, hXYX]
  have hYXY : y * x * y = x * y * y := by rw [hComm]
  have hYYX : y * y * x = x * y * y := by rw [mul_assoc, hComm, ← mul_assoc, hComm]
  calc
    _ = x * x * x + (x * x * y + x * y * x + y * x * x) +
        (x * y * y + y * x * y + y * y * x) + y * y * y := by noncomm_ring
    _ = _ := by
      rw [hXYX, hYXX, hYXY, hYYX]
      noncomm_ring

/-- Trace of the cube of a matrix shifted by a scalar. -/
private theorem trace_cube_add_scalar {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (c : ℂ) :
    trace ((M + c • (1 : Matrix n n ℂ)) ^ 3) =
      trace (M * M * M) + 3 * c * trace (M * M) + 3 * c ^ 2 * trace M +
        c ^ 3 * (Fintype.card n : ℂ) := by
  rw [cube_add_of_commuting M (c • 1) (by simp)]
  simp only [trace_add, trace_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_eq_mul,
    zsmul_eq_mul, Matrix.trace_one, Int.cast_ofNat, one_mul]
  ring

private theorem trace_cube_two_of_traceless (B : Matrix (Fin 2) (Fin 2) ℂ) (hB : trace B = 0) :
    trace (B * B * B) = 0 := by
  rw [Matrix.trace_fin_two] at hB ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (B 0 0 ^ 2 - B 0 0 * B 1 1 + B 1 1 ^ 2 + 3 * B 0 1 * B 1 0) * hB

private theorem trace_quark_doublet (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : trace A = 0) (hB : trace B = 0) :
    let M := A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ B
    trace (M * M * M) = 2 * trace (A * A * A) ∧
      trace (M * M) = 2 * trace (A * A) + 3 * trace (B * B) ∧ trace M = 0 := by
  intro M
  set X := A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) with hX
  set Y := (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ B with hY
  have hXY : X * Y = A ⊗ₖ B := by rw [hX, hY, ← mul_kronecker_mul, mul_one, one_mul]
  have hYX : Y * X = X * Y := by
    rw [hXY, hX, hY, ← mul_kronecker_mul, mul_one, one_mul]
  have hXX : X * X = (A * A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hX, ← mul_kronecker_mul, one_mul]
  have hYY : Y * Y = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (B * B) := by
    rw [hY, ← mul_kronecker_mul, one_mul]
  have hXXX : X * X * X = (A * A * A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hXX, hX, ← mul_kronecker_mul, one_mul]
  have hXXY : X * X * Y = (A * A) ⊗ₖ B := by
    rw [hXX, hY, ← mul_kronecker_mul, mul_one, one_mul]
  have hXYY : X * Y * Y = A ⊗ₖ (B * B) := by
    rw [hXY, hY, ← mul_kronecker_mul, mul_one]
  have hYYY : Y * Y * Y = (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (B * B * B) := by
    rw [hYY, hY, ← mul_kronecker_mul, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · have hCube : M * M * M = X * X * X + (3 : ℤ) • (X * X * Y) + (3 : ℤ) • (X * Y * Y) +
        Y * Y * Y := by
      rw [← cube_add_of_commuting X Y hYX, pow_succ, pow_two]
    rw [hCube]
    simp only [trace_add, trace_smul, hXXX, hXXY, hXYY, hYYY, trace_kronecker, Matrix.trace_one,
      hA, hB, trace_cube_two_of_traceless B hB, mul_zero, zero_mul, smul_zero, add_zero,
      Fintype.card_fin]
    push_cast
    ring
  · have hSquare : M * M = X * X + (2 : ℤ) • (X * Y) + Y * Y := by
      calc
        M * M = X * X + X * Y + Y * X + Y * Y := by
          change (X + Y) * (X + Y) = _
          noncomm_ring
        _ = _ := by
          rw [hYX]
          noncomm_ring
    rw [hSquare]
    simp only [trace_add, trace_smul, hXX, hXY, hYY, trace_kronecker, Matrix.trace_one, hA,
      zero_mul, smul_zero, add_zero, Fintype.card_fin]
    push_cast
    ring
  · change trace (X + Y) = 0
    rw [trace_add, hX, hY, trace_kronecker, trace_kronecker, hA, hB, zero_mul, mul_zero, add_zero]

/-- Decomposition of the generation's cubic trace into its three charge conditions. -/
theorem sm_gauge_cubic_trace (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : trace A = 0) (hB : trace B = 0) (q u d l e : ℂ) :
    smGaugeCubicTrace A B q u d l e =
      3 * trace (A * A) * (2 * q + u + d) + 3 * trace (B * B) * (3 * q + l) +
        (6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3) := by
  obtain ⟨hCube, hSquare, hLinear⟩ := trace_quark_doublet A B hA hB
  have hBarSquare : trace (-Aᵀ * -Aᵀ) = trace (A * A) := by
    rw [neg_mul_neg, ← transpose_mul, trace_transpose]
  have hBarCube : trace (-Aᵀ * -Aᵀ * -Aᵀ) = -trace (A * A * A) := by
    rw [neg_mul_neg, mul_neg, trace_neg, ← transpose_mul, ← transpose_mul, trace_transpose,
      mul_assoc]
  have hBarLinear : trace (-Aᵀ) = 0 := by rw [trace_neg, trace_transpose, hA, neg_zero]
  unfold smGaugeCubicTrace
  rw [trace_cube_add_scalar, trace_cube_add_scalar, trace_cube_add_scalar, trace_cube_add_scalar,
    hCube, hSquare, hLinear, hBarCube, hBarSquare, hBarLinear,
    trace_cube_two_of_traceless B hB, hB]
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- The perturbative cubic trace vanishes identically iff the three charge conditions hold. -/
theorem sm_gauge_cubic_trace_eq_zero_iff (q u d l e : ℂ) :
    (∀ (A : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ), trace A = 0 → trace B = 0 →
        smGaugeCubicTrace A B q u d l e = 0) ↔
      2 * q + u + d = 0 ∧ 3 * q + l = 0 ∧
        6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0 := by
  constructor
  · intro h
    have hTraceA : trace (!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) = 0 := by
      simp [Matrix.trace_fin_three]
    have hTraceB : trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      simp [Matrix.trace_fin_two]
    have hSquareA : trace ((!![1, 0, 0; 0, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ) *
        !![1, 0, 0; 0, -1, 0; 0, 0, 0]) = 2 := by
      norm_num [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    have hSquareB : trace ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1]) = 2 := by
      norm_num [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    have hZeroA : trace (0 : Matrix (Fin 3) (Fin 3) ℂ) = 0 := trace_zero _ _
    have hZeroB : trace (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := trace_zero _ _
    have hCubic := h 0 0 hZeroA hZeroB
    rw [sm_gauge_cubic_trace 0 0 hZeroA hZeroB, mul_zero, mul_zero, hZeroA, hZeroB] at hCubic
    have hColor := h _ 0 hTraceA hZeroB
    rw [sm_gauge_cubic_trace _ 0 hTraceA hZeroB, hSquareA, mul_zero, hZeroB] at hColor
    have hWeak := h 0 _ hZeroA hTraceB
    rw [sm_gauge_cubic_trace 0 _ hZeroA hTraceB, hSquareB, mul_zero, hZeroA] at hWeak
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 6 : ℂ) * hColor - (1 / 6 : ℂ) * hCubic
    · linear_combination (1 / 6 : ℂ) * hWeak - (1 / 6 : ℂ) * hCubic
    · linear_combination hCubic
  · rintro ⟨hColor, hWeak, hCubic⟩ A B hA hB
    rw [sm_gauge_cubic_trace A B hA hB, hColor, hWeak, hCubic]
    ring

end Coelestis.ParticlePhysics
