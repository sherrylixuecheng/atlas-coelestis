import Mathlib.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic

/-!
# SS-48 · Commutator estimates for Bieberbach's first theorem in every dimension

For invertible elements `A, B` of a normed ring whose inverses have norm at most one (for example
orthogonal matrices in the operator norm), `‖A B A⁻¹ B⁻¹ - 1‖ ≤ 2 ‖A - 1‖ ‖B - 1‖`. The translation
part of the commutator of two affine maps `x ↦ A x + a` and `x ↦ B x + b` equals
`(A - 1) b + (1 - C) b + A (1 - B) A⁻¹ a`, where `C` is the linear part. Together with a scalar
comparison of components, these identities give the descent step in the proof that a
crystallographic isometry with linear part at distance at most `1/2` from the identity is a
translation. The compactness arguments and the conclusion are in the note.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- The commutator of two near-identity elements is quadratically close to the identity. -/
theorem commutator_sub_one_norm_le {R : Type*} [NormedRing R] (A B : Rˣ)
    (hA : ‖((A⁻¹ : Rˣ) : R)‖ ≤ 1) (hB : ‖((B⁻¹ : Rˣ) : R)‖ ≤ 1) :
    ‖(A : R) * B * ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R) - 1‖ ≤
      2 * ‖(A : R) - 1‖ * ‖(B : R) - 1‖ := by
  have hCancel : (B : R) * A * ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R) = 1 := by
    rw [mul_assoc (B : R), Units.mul_inv, mul_one, Units.mul_inv]
  have hFactor : (A : R) * B * ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R) - 1 =
      (((A : R) - 1) * ((B : R) - 1) - ((B : R) - 1) * ((A : R) - 1)) *
        ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R) := by
    have hBracket : ((A : R) - 1) * ((B : R) - 1) - ((B : R) - 1) * ((A : R) - 1) =
        (A : R) * B - (B : R) * A := by noncomm_ring
    rw [hBracket, sub_mul, sub_mul, hCancel]
  set Q : R := ((A : R) - 1) * ((B : R) - 1) - ((B : R) - 1) * ((A : R) - 1) with hQ
  have hQNorm : ‖Q‖ ≤ 2 * ‖(A : R) - 1‖ * ‖(B : R) - 1‖ := by
    calc ‖Q‖ ≤ ‖((A : R) - 1) * ((B : R) - 1)‖ + ‖((B : R) - 1) * ((A : R) - 1)‖ :=
          norm_sub_le _ _
      _ ≤ ‖(A : R) - 1‖ * ‖(B : R) - 1‖ + ‖(B : R) - 1‖ * ‖(A : R) - 1‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  rw [hFactor]
  calc ‖Q * ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R)‖
      ≤ ‖Q * ((A⁻¹ : Rˣ) : R)‖ * ‖((B⁻¹ : Rˣ) : R)‖ := norm_mul_le _ _
    _ ≤ ‖Q * ((A⁻¹ : Rˣ) : R)‖ := mul_le_of_le_one_right (norm_nonneg _) hB
    _ ≤ ‖Q‖ * ‖((A⁻¹ : Rˣ) : R)‖ := norm_mul_le _ _
    _ ≤ ‖Q‖ := mul_le_of_le_one_right (norm_nonneg _) hA
    _ ≤ _ := hQNorm

/-- Translation part of the commutator of two affine maps. The left side is
`α β α⁻¹ β⁻¹` applied to the origin. -/
theorem commutator_translation_part {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (A B : Rˣ) (a b : V) :
    a + (A : R) • (b + (B : R) • (((A⁻¹ : Rˣ) : R) •
        ((((B⁻¹ : Rˣ) : R) • ((0 : V) - b)) - a))) =
      ((A : R) - 1) • b +
        (1 - (A : R) * B * ((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R)) • b +
        ((A : R) * (1 - (B : R)) * ((A⁻¹ : Rˣ) : R)) • a := by
  have hA : (A : R) • (((A⁻¹ : Rˣ) : R) • a) = a := by
    rw [smul_smul, Units.mul_inv, one_smul]
  simp only [zero_sub, smul_sub, smul_neg, smul_add, sub_smul, one_smul, mul_smul, hA]
  abel

/-- Scalar form of the descent step: `p, q` are the components of `b` along the maximal and the
remaining directions, `P, Q` those of the new translation part. The new vector keeps its larger
component along the maximal direction. -/
theorem commutator_component_descent {M M' p q P Q r : ℝ} (hq : 0 ≤ q) (hqp : q < p)
    (hM' : 0 ≤ M') (hGap : M' < M) (hP : M * p - r ≤ P) (hQ : Q ≤ M' * q + r)
    (hr : 4 * r ≤ (M - M') * p) : Q < P := by
  have hp : 0 < p := hq.trans_lt hqp
  have h1 : M' * q ≤ M' * p := mul_le_mul_of_nonneg_left hqp.le hM'
  have h2 : 0 < (M - M') * p := mul_pos (sub_pos.mpr hGap) hp
  nlinarith

end Coelestis.SolidState
