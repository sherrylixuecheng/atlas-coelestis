import CoelestisStatements.GeneralRelativity.HawkingPenroseIndexObstruction
import CoelestisStatements.GeneralRelativity.HawkingPenroseTransverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Matrix.Normed

/-!
# GR-14 · Index comparison for vertex screen Jacobi fields

The polarized Green identity gives the terminal boundary pairing.
A linear taper bounds the index in the regular case. At a Jacobi
zero, a terminal-slope perturbation gives the negative index.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Matrix Manifold
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {d : ℕ}

/-- The screen Jacobi equation in the parallel-frame convention of
    `vecIndexForm`. The endpoint derivatives are within the closed interval. -/
def PointScreenJacobiEquation (K : ℝ → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ)
    (y v : ℝ → Fin d → ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ i,
    HasDerivWithinAt (fun s ↦ y s i) (v t i) (Icc a b) t ∧
    HasDerivWithinAt (fun s ↦ v s i) (-(K t *ᵥ y t) i) (Icc a b) t

/-- A pointwise screen Jacobi solution integrates the polarized index density
    to its boundary pairing. This uses only first derivatives of the coordinate
    fields and continuity of the tidal coefficients. -/
theorem hawking_penrose_screen_jacobi_green
    {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc a b))
    {y v z w : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K a b y v)
    (hTest : ∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun s ↦ z s i) (w t i) (Icc a b) t)
    (hTestVelocity : ∀ i, ContinuousOn (fun s ↦ w s i) (Icc a b)) :
    (∫ t in a..b, (v t ⬝ᵥ w t - (K t *ᵥ y t) ⬝ᵥ z t)) =
      v b ⬝ᵥ z b - v a ⬝ᵥ z a := by
  sorry

/-- The trace of the endpoint derivative of normalized vertex Jacobi columns
    bounds the sum of the fixed-endpoint indices after linear tapering.
    A negative trace therefore gives a negative test on each sufficiently
    long continuation with nonnegative screen Ricci trace. -/
theorem hawking_penrose_negative_screen_index_of_jacobi_trace
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t ∈ Icc a b, 0 ≤ trace (K t))
    (hTime : (∑ i, U i a i) + (d : ℝ) / (b - a) < 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  sorry

/-- A negative normalized vertex trace gives an explicit finite comparison
    time, without an immersion of a cut at the matching parameter. -/
theorem hawking_penrose_exists_negative_screen_index_of_jacobi_trace
    {a : ℝ} (ha : 0 < a)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : Continuous K)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t, a ≤ t → 0 ≤ trace (K t))
    (hNegative : (∑ i, U i a i) < 0) :
    ∃ b > a, ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  sorry

/-- A vertex screen Jacobi field with a transverse zero produces a negative
    fixed-endpoint index on every longer window. The derivative at the hit is
    required to be nonzero. No scalar decoupling of the tidal matrix is assumed. -/
theorem hawking_penrose_negative_screen_index_beyond_jacobi_zero
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    (hSymm : ∀ t, (K t)ᵀ = K t)
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K 0 a y v)
    (hVertex : y 0 = 0) (hZero : y a = 0) (hSlope : v a ≠ 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  sorry

open scoped Matrix.Norms.Operator in
/-- A screen Jacobi solution with zero terminal value and slope vanishes.
    The proof reverses time and applies a Grönwall bound to the coupled
    first-order system; continuity of the matrix suffices. -/
theorem hawking_penrose_screen_jacobi_zero_of_terminal_data
    {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc a b))
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K a b y v)
    (hy : y b = 0) (hv : v b = 0) :
    ∀ t ∈ Icc a b, y t = 0 ∧ v t = 0 := by
  sorry

/-- A nontrivial initial angular derivative cannot vanish again at a
    zero of the corresponding screen Jacobi field. -/
theorem hawking_penrose_screen_jacobi_slope_ne_zero_at_hit
    {a : ℝ} (ha : 0 ≤ a)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 a))
    {y v : ℝ → Fin d → ℝ} (hJacobi : PointScreenJacobiEquation K 0 a y v)
    (hAngular : v 0 ≠ 0) (hHit : y a = 0) : v a ≠ 0 := by
  sorry

/-- A nonzero kernel vector of the vertex Jacobi matrix gives a negative
    index beyond the hit. Its slope at the hit is forced to be nonzero
    by uniqueness, using the initial angular derivatives of the columns. -/
theorem hawking_penrose_negative_screen_index_of_vertex_jacobi_kernel
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {K : ℝ → Matrix (Fin d) (Fin d) ℝ} (hK : ContinuousOn K (Icc 0 b))
    (hSymm : ∀ t, (K t)ᵀ = K t)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hAngular : ∀ i, U i 0 = Pi.single i 1)
    (hKernel : ∃ c : Fin d → ℝ, c ≠ 0 ∧
      ((Matrix.of (fun j i ↦ Y i a j)) *ᵥ c) = 0) :
    ∃ η η' : ℝ → Fin d → ℝ, VecAdmissibleVariation 0 b η η' ∧
      (∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b) ∧
      vecIndexForm K 0 b η η' < 0 := by
  sorry

/-- Normalize genuine vertex columns by right multiplication with the
    inverse of their value at the observation time. The normalized slope
    trace is the trace of the slope matrix multiplied by that same inverse. -/
theorem hawking_penrose_normalize_vertex_screen_jacobi
    {a : ℝ} {K : ℝ → Matrix (Fin d) (Fin d) ℝ} {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation K 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hInv : (Matrix.of (fun j i ↦ Y i a j)) * R = 1) :
    ∃ A B : Fin d → ℝ → Fin d → ℝ,
      (∀ i, PointScreenJacobiEquation K 0 a (A i) (B i)) ∧
      (∀ i, A i 0 = 0) ∧ (∀ i, A i a = Pi.single i 1) ∧
      (∑ i, B i a i) = Matrix.trace ((Matrix.of (fun j i ↦ U i a j)) * R) := by
  sorry

end Coelestis.GeneralRelativity
