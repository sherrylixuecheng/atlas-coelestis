import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith

/-!
# CB-14 · Löwdin symmetric orthogonalization as a least-squares minimizer

The columns of a finite real or complex matrix `A` give the original orbitals in
orthonormal coordinates. Assume the Gram matrix `S = Aᴴ * A` is positive definite,
so the columns are linearly independent. The Löwdin frame is `U = A * (S^(1/2))⁻¹`.
Its Gram matrix is the identity, and it uniquely minimizes the summed squared
column distances from `A` among all frames with identity Gram matrix.

Write `H = S^(1/2)` and `A = U * H`. For an orthonormal competitor `Q`, expanding
the objective and cycling the trace gives the optimality gap
`re tr((Q - U) * H * (Q - U)ᴴ)`. Factoring `H` by its own positive square root
expresses the gap as a sum of squares, with equality only when `Q = U`.

Catalogue id: CB-14. The setting allows rectangular coordinate matrices. Rank-deficient
Gram matrices and infinite-dimensional limits are outside the statement.
-/

open scoped MatrixOrder ComplexOrder
open Matrix

namespace Coelestis.Bonding

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The Löwdin frame, obtained by right multiplication by the inverse positive square root. -/
noncomputable def loewdinFrame (A : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  A * (CFC.sqrt (Aᴴ * A))⁻¹

/-- The sum of squared norms of the corresponding column differences. -/
noncomputable def orbitalDistanceSq (A Q : Matrix m n 𝕜) : ℝ :=
  RCLike.re (((Q - A)ᴴ * (Q - A)).trace)

private theorem loewdin_sqrt_isUnit (A : Matrix m n 𝕜) (hA : (Aᴴ * A).PosDef) :
    IsUnit (CFC.sqrt (Aᴴ * A)) := by
  rw [← isUnit_mul_self_iff, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]
  exact hA.isUnit

/-- **(CB-14.1)** The Löwdin frame has orthonormal columns. -/
theorem loewdinFrame_orthonormal (A : Matrix m n 𝕜) (hA : (Aᴴ * A).PosDef) :
    (loewdinFrame A)ᴴ * loewdinFrame A = 1 := by
  let H := CFC.sqrt (Aᴴ * A)
  have hHerm : Hᴴ = H := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hSquare : H * H = Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp (loewdin_sqrt_isUnit A hA)
  change (A * H⁻¹)ᴴ * (A * H⁻¹) = 1
  rw [conjTranspose_mul, conjTranspose_nonsing_inv, hHerm,
    ← Matrix.mul_assoc, Matrix.mul_assoc H⁻¹, ← hSquare, ← Matrix.mul_assoc H⁻¹,
    nonsing_inv_mul H hDet, one_mul, mul_nonsing_inv H hDet]

omit [DecidableEq n] in
private theorem re_trace_cross (X Y : Matrix m n 𝕜) :
    RCLike.re ((Xᴴ * Y).trace) = RCLike.re ((Yᴴ * X).trace) := by
  have h := congrArg RCLike.re (Matrix.trace_conjTranspose (Xᴴ * Y))
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, RCLike.star_def,
    RCLike.conj_re] using h.symm

omit [DecidableEq n] in
private theorem orbitalDistanceSq_expand (A Q : Matrix m n 𝕜) :
    orbitalDistanceSq A Q =
      RCLike.re ((Qᴴ * Q).trace) - 2 * RCLike.re ((Qᴴ * A).trace) +
        RCLike.re ((Aᴴ * A).trace) := by
  simp only [orbitalDistanceSq, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, map_sub, re_trace_cross A Q]
  linarith

/-- **(CB-14.2)** Every other orthonormal frame has strictly larger squared distance. -/
theorem loewdinFrame_closest (A Q : Matrix m n 𝕜) (hA : (Aᴴ * A).PosDef)
    (hQ : Qᴴ * Q = 1) (hOther : Q ≠ loewdinFrame A) :
    orbitalDistanceSq A (loewdinFrame A) < orbitalDistanceSq A Q := by
  let U := loewdinFrame A
  let H := CFC.sqrt (Aᴴ * A)
  let J := CFC.sqrt H
  have hH : 0 ≤ H := CFC.sqrt_nonneg _
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp (loewdin_sqrt_isUnit A hA)
  have hFactor : U * H = A := nonsing_inv_mul_cancel_right H A hDet
  have hU : Uᴴ * U = 1 := loewdinFrame_orthonormal A hA
  have hGap : orbitalDistanceSq A Q - orbitalDistanceSq A U =
      RCLike.re (((Q - U) * H * (Q - U)ᴴ).trace) := by
    have hSelf : Uᴴ * A = H := by rw [← hFactor, ← Matrix.mul_assoc, hU, one_mul]
    have hHerm : Hᴴ = H := hH.posSemidef.isHermitian.eq
    have hCycle : ((Uᴴ * Q) * H).trace = (Aᴴ * Q).trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← hHerm, ← conjTranspose_mul, hFactor]
    have hExpand : ((Q - U) * H * (Q - U)ᴴ).trace =
        H.trace - (Qᴴ * A).trace - ((Uᴴ * Q) * H).trace + H.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hQ, hU, Matrix.one_mul,
        Matrix.mul_assoc Qᴴ U H, hFactor, trace_sub]
      ring
    rw [orbitalDistanceSq_expand, orbitalDistanceSq_expand, hQ, hU, hSelf, hExpand, hCycle]
    simp only [map_sub, map_add, re_trace_cross A Q]
    linarith
  have hJSquare : J * J = H := CFC.sqrt_mul_sqrt_self _ hH
  have hJHerm : Jᴴ = J := (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have hJDet : IsUnit J.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← isUnit_mul_self_iff, hJSquare]
    exact loewdin_sqrt_isUnit A hA
  let W := (Q - U) * J
  have hW : W ≠ 0 := by
    intro hZero
    apply hOther
    apply sub_eq_zero.mp
    calc
      Q - U = W * J⁻¹ := (mul_nonsing_inv_cancel_right J (Q - U) hJDet).symm
      _ = 0 := by rw [hZero, Matrix.zero_mul]
  have hWW : W * Wᴴ = (Q - U) * H * (Q - U)ᴴ := by
    dsimp only [W]
    rw [conjTranspose_mul, hJHerm, ← Matrix.mul_assoc, Matrix.mul_assoc (Q - U), hJSquare]
  have hStrict : 0 < (W * Wᴴ).trace :=
    lt_of_le_of_ne (posSemidef_self_mul_conjTranspose W).trace_nonneg
      (fun hZero => hW (trace_mul_conjTranspose_self_eq_zero_iff.mp hZero.symm))
  apply sub_pos.mp
  rw [hGap, ← hWW]
  exact (RCLike.pos_iff.mp hStrict).1

end Coelestis.Bonding
