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

Catalogue id: PP-01. Draft author: Claude Opus 5.6. Unbuilt.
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

private theorem ym_gauge_product {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (hLeft : h * g = 1) (i j : Fin 3) :
    ymGaugeConnection g h G A i * ymGaugeConnection g h G A j =
      g * (A i * A j) * h - g * A i * (h * G j * h) - G i * A j * h + G i * (h * G j * h) := by
  unfold ymGaugeConnection
  calc
    _ = g * A i * (h * g) * A j * h - g * A i * (h * G j * h) - G i * (h * g) * A j * h +
        G i * (h * G j * h) := by noncomm_ring
    _ = _ := by
      rw [hLeft, mul_one, mul_one]
      noncomm_ring

/-- Curvature transformation without assuming equality of mixed second derivatives. -/
theorem ym_curvature_gauge_transform {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (S D : Fin 3 → Fin 3 → R) (hLeft : h * g = 1) (i j : Fin 3) :
    ymJetCurvature (ymGaugeConnection g h G A) (ymGaugeConnectionDerivative g h G A S D) i j =
      g * ymJetCurvature A D i j * h + (S j i - S i j) * h := by
  unfold ymJetCurvature
  rw [ym_gauge_product g h G A hLeft i j, ym_gauge_product g h G A hLeft j i]
  unfold ymGaugeConnectionDerivative
  noncomm_ring

/-- Covariance of a curvature component is equivalent to equality of the mixed derivatives. -/
theorem ym_curvature_covariant_iff_mixed_eq {R : Type*} [Ring R] (g h : R) (G A : Fin 3 → R)
    (S D : Fin 3 → Fin 3 → R) (hLeft : h * g = 1) (i j : Fin 3) :
    ymJetCurvature (ymGaugeConnection g h G A) (ymGaugeConnectionDerivative g h G A S D) i j =
      g * ymJetCurvature A D i j * h ↔ S i j = S j i := by
  rw [ym_curvature_gauge_transform g h G A S D hLeft i j]
  constructor
  · intro hCovariant
    have hZero : (S j i - S i j) * h = 0 := add_eq_left.mp hCovariant
    have hDifference : S j i - S i j = 0 := by
      calc
        S j i - S i j = (S j i - S i j) * h * g := by rw [mul_assoc, hLeft, mul_one]
        _ = 0 := by rw [hZero, zero_mul]
    exact (sub_eq_zero.mp hDifference).symm
  · intro hSymmetric
    rw [hSymmetric, sub_self, zero_mul, add_zero]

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
  have hhDeriv := hhDiff.hasDerivAt
  have hConstant : HasDerivAt (fun s => h s * g s) 0 t := by
    have hOne : (fun s => h s * g s) = fun _ => (1 : 𝔸) := funext hLeft
    rw [hOne]
    exact hasDerivAt_const t (1 : 𝔸)
  have hLeibniz : deriv h t * g t + h t * Gi = 0 := (hhDeriv.fun_mul hg).unique hConstant
  have hInverse : deriv h t = -(h t * Gi * h t) := by
    calc
      deriv h t = deriv h t * g t * h t := by rw [mul_assoc, hRight, mul_one]
      _ = -(h t * Gi) * h t := by rw [eq_neg_of_add_eq_zero_left hLeibniz]
      _ = _ := neg_mul _ _
  have hTotal := ((hg.fun_mul hAj).fun_mul hhDeriv).fun_sub (hGj.fun_mul hhDeriv)
  refine hTotal.congr_deriv ?_
  rw [hInverse]
  noncomm_ring

end Coelestis.ParticlePhysics
