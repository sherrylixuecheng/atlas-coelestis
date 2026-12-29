import CoelestisStatements.GeneralRelativity.HawkingPenroseLorentzianWindow
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex

/-!
# GR-14 · The intrinsic index form in a parallel screen frame

Lift a vector of scalar coefficients by summing the corresponding parallel screen
vectors. The Gram matrix is minus the identity in the vendor's metric signature.
The matrix of tidal coefficients is the negative of the actual curvature pairing,
with the first matrix index in the second slot of that pairing. The covariant
Leibniz rule and parallelism identify the derivative of the lifted field almost
everywhere. These facts give the sign reversal of the entire index form, including
off-diagonal tidal terms.

The intrinsic identity holds for Atlas's admissible variations. The proper-time
comparison obtains the vendor's closed-piece `C¹` regularity of the lift from
the same regularity of the scalar coefficients. Atlas's admissibility controls
derivatives outside finitely many breaks and need not supply their one-sided limits. On a nondegenerate null geodesic segment,
parallel transport constructs the required negative-orthonormal screen. The
trace of the resulting tidal matrix is the actual null Ricci curvature.

This uses the Apache-2.0 or4nge19/pseudo-riemannian pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set MeasureTheory PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Matrix
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {γ : ℝ → M} {a b : ℝ} {d : ℕ}

local notation "segment" => Icc a b
local notation "tangent[" t "]" => TotalSpace.snd (velocityWithin I γ segment t)

/-- Lift scalar screen components to a transverse tangent field. -/
noncomputable def hawkingPenroseScreenLift (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (η : ℝ → Fin d → ℝ) : ∀ t, TangentSpace I (γ t) :=
  ∑ i, fun t ↦ η t i • Y i t

/-- The tidal map in a negative-orthonormal screen, with the range index first. -/
noncomputable def hawkingPenroseScreenTidal
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    (γ : ℝ → M) (a b : ℝ) (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (Y j t)) (Y i t)

/-- In a parallel negative-orthonormal frame, the intrinsic index on a lifted
variation is the negative of Atlas's screen index. -/
theorem hawking_penrose_indexForm_eq_neg_screen (hab : a < b)
    (hg : cov.IsGeodesicOn γ segment)
    (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ segment (Y i))
    (hGram : ∀ t ∈ segment, ∀ i j,
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    {η η' : ℝ → Fin d → ℝ} (hAdmissible : VecAdmissibleVariation a b η η') :
    cov.indexForm γ a b (hawkingPenroseScreenLift Y η) (hawkingPenroseScreenLift Y η) =
      -vecIndexForm (hawkingPenroseScreenTidal cov γ a b Y) a b η η' := by
  sorry

/-- Parallel transport of an initial screen basis gives a negative-orthonormal
screen along a null geodesic, everywhere orthogonal to the geodesic velocity. -/
theorem hawking_penrose_exists_parallel_null_screen
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] (hab : a < b) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : cov.IsGeodesicOn γ segment) (hNull : IsNull (tangent[a])) :
    ∃ Y : Fin (Module.finrank ℝ E - 2) → ∀ t, TangentSpace I (γ t),
      (∀ i, cov.IsParallelOn γ segment (Y i)) ∧
      ∀ t ∈ segment,
        (∀ i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0) ∧
        (∀ i, pseudoInner ℝ (tangent[t]) (Y i t) = 0) := by
  sorry

/-- The trace of the actual null tidal matrix is the null Ricci contraction,
provided the frame has the screen dimension. -/
theorem hawking_penrose_trace_screenTidal_eq_ricci
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hm : cov.IsPseudoMetricCompatible)
    (Y : Fin d → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hNull : pseudoInner ℝ (tangent[t]) (tangent[t]) = 0)
    (hDimension : Module.finrank ℝ E = d + 2)
    (hGram : ∀ i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    (hScreen : ∀ i, pseudoInner ℝ (tangent[t]) (Y i t) = 0) :
    trace (hawkingPenroseScreenTidal cov γ a b Y t) =
      cov.ricci (γ t) (tangent[t]) (tangent[t]) := by
  sorry

/-- A negative screen index precludes proper-time maximality on an actual
manifold segment when the scalar components are `C¹` on the closed pieces. -/
theorem hawking_penrose_length_lt_timeSeparation_of_parallel_screen
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] {o : TimeOrientation I M} {b : ℝ}
    (hb : 0 < b) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ Icc 0 b, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hFuture : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0))
    (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (hGram : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hScreen : ∀ i, pseudoInner ℝ (Y i 0) (velocityWithin I γ (Icc 0 b) 0).2 = 0)
    {η η' : ℝ → Fin d → ℝ} (hAdmissible : VecAdmissibleVariation 0 b η η')
    (hRegular : ∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b)
    (hNegative : vecIndexForm (hawkingPenroseScreenTidal cov γ 0 b Y) 0 b η η' < 0) :
    ENNReal.ofReal (lorentzianLength I γ 0 b) < o.timeSeparation (γ 0) (γ b) := by
  sorry

end Coelestis.GeneralRelativity
