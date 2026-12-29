import Coelestis.ParticlePhysics.YangMillsBianchi

import Mathlib.Analysis.Calculus.Deriv.Mul

import Mathlib.Analysis.Calculus.Deriv.Add

import Mathlib.Tactic.NoncommRing

/-!
# PP-01 · Gauge covariance of the Yang–Mills curvature and the role of mixed derivatives

For an invertible gauge function `g` with inverse `h`, first derivatives `G_i = ∂_i g` and second
derivatives `S_ij = ∂_i ∂_j g`, the transformed connection is `A'_j = g A_j h − G_j h`. Its
derivative follows from the Leibniz rule and `∂_i h = −h G_i h`. The curvature components satisfy
`F'_ij = g F_ij h + (S_ji − S_ij) h`.
Hence the curvature transforms covariantly exactly when the mixed second derivatives of `g` agree.

Setting: an associative ring for the pointwise identity; a real normed algebra and one real
parameter for the derivative formula. The convention is `∇ = d + A`. Not covered: the action, its
integral, and the Yang–Mills equations on a manifold.

Proof sketch: expand the commutator, cancel `h g = 1`, and collect terms.

Catalogue id: PP-01. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

/-- Gauge-transformed connection value `g A_j h − (∂_j g) h`. -/
def ymGaugeConnection {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R) (j : Fin 3) : R :=
  g * A j * h - G j * h

/-- Derivative `∂_i A'_j` of the transformed connection, from the Leibniz rule. -/
def ymGaugeConnectionDerivative {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (S D : Fin 3 → Fin 3 → R) (i j : Fin 3) : R :=
  G i * A j * h + g * D i j * h - g * A j * (h * G i * h) - S i j * h + G j * (h * G i * h)

/-- Curvature transformation without assuming equality of mixed second derivatives. -/
theorem ym_curvature_gauge_transform {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (S D : Fin 3 → Fin 3 → R) (hLeft : h * g = 1) (i j : Fin 3) :
    ymJetCurvature (ymGaugeConnection g h G A) (ymGaugeConnectionDerivative g h G A S D) i j =
      g * ymJetCurvature A D i j * h + (S j i - S i j) * h := by
  have hCancel (x : R) : h * (g * x) = x := by rw [← mul_assoc, hLeft, one_mul]
  unfold ymJetCurvature ymGaugeConnection ymGaugeConnectionDerivative
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_assoc, hCancel]
  noncomm_ring

/-- Covariance of a curvature component is equivalent to equality of the mixed derivatives. -/
theorem ym_curvature_covariant_iff_mixed_eq {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (S D : Fin 3 → Fin 3 → R) (hLeft : h * g = 1) (i j : Fin 3) :
    ymJetCurvature (ymGaugeConnection g h G A) (ymGaugeConnectionDerivative g h G A S D) i j =
      g * ymJetCurvature A D i j * h ↔ S i j = S j i := by
  rw [ym_curvature_gauge_transform g h G A S D hLeft]
  constructor
  · intro he
    have hz : (S j i - S i j) * h = 0 := add_left_cancel (he.trans (add_zero _).symm)
    have hEq := congrArg (fun z => z * g) hz
    rw [mul_assoc, hLeft, mul_one, zero_mul] at hEq
    exact (sub_eq_zero.mp hEq).symm
  · intro he
    rw [he, sub_self, zero_mul, add_zero]

/-- The derivative formula used in `ymGaugeConnectionDerivative` holds along every differentiable
curve. Here `Gj` is `∂_j g`, `Aj` a connection component, and `s` the coordinate `x_i`. -/
theorem ym_gauge_connection_hasDerivAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (g h Gj Aj : ℝ → 𝔸) (Gi Sij Dij : 𝔸) (t : ℝ)
    (hg : HasDerivAt g Gi t) (hhDiff : DifferentiableAt ℝ h t)
    (hGj : HasDerivAt Gj Sij t) (hAj : HasDerivAt Aj Dij t)
    (hLeft : ∀ s, h s * g s = 1) (hRight : ∀ s, g s * h s = 1) :
    HasDerivAt (fun s => g s * Aj s * h s - Gj s * h s)
      (Gi * Aj t * h t + g t * Dij * h t - g t * Aj t * (h t * Gi * h t) - Sij * h t +
        Gj t * (h t * Gi * h t)) t := by
  have hPoint : (fun s => h s * g s) = fun _ => 1 := funext hLeft
  have hProduct := hhDiff.hasDerivAt.mul hg
  change HasDerivAt (fun s => h s * g s) _ t at hProduct
  rw [hPoint] at hProduct
  have hSum := hProduct.unique (hasDerivAt_const t (1 : 𝔸))
  have hRightMul := congrArg (fun z => z * h t) hSum
  change (deriv h t * g t + h t * Gi) * h t = 0 * h t at hRightMul
  rw [add_mul, mul_assoc (deriv h t) (g t) (h t), hRight t, mul_one, zero_mul] at hRightMul
  have hhEq : deriv h t = -(h t * Gi * h t) := eq_neg_of_add_eq_zero_left hRightMul
  have hh : HasDerivAt h (-(h t * Gi * h t)) t := hhEq ▸ hhDiff.hasDerivAt
  convert ((hg.mul hAj).mul hh).sub (hGj.mul hh) using 1
  simp only [Pi.mul_apply]
  noncomm_ring

end Coelestis.ParticlePhysics
