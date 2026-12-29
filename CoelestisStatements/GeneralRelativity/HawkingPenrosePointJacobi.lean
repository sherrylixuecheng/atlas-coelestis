import CoelestisStatements.GeneralRelativity.HawkingPenroseVertexJacobiIndexAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenroseVertexJacobiSprayAssembly
import CoelestisStatements.GeneralRelativity.HawkingPenroseIntrinsicScreen

/-!
# GR-14 · Vertex Jacobi fields and a fixed-endpoint null shortcut

In a parallel screen frame the Jacobi equation gives a Green identity.
Normalize the vertex columns at an interior parameter and taper them
linearly to the terminal event. The sum of the indices is bounded above
by the endpoint derivative trace plus the taper energy. A negative
trace and nonnegative Ricci convergence therefore give an actual
chronological shortcut from the vertex.

The first-order variational equation of the actual geodesic spray gives
the intrinsic Jacobi equation, and parallel screen projection identifies
its vertex columns with the differential of the point exponential.
A nontrivial screen kernel gives a shortcut beyond a focal parameter.
At an invertible screen value, the slope trace normalized by its inverse
gives a second shortcut criterion under null Ricci convergence. The
variation uses a fixed vertex and needs no smooth optical cut.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Matrix Bundle Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {d : ℕ}

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Project the intrinsic Jacobi equation to a parallel screen frame. The
    component `yᵢ=-g(J,Fᵢ)` satisfies the screen Jacobi equation with the
    same tidal matrix used by the fixed-endpoint index form. -/
theorem hawking_penrose_screen_jacobi_of_intrinsic_jacobi
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hm : cov.IsPseudoMetricCompatible)
    (F : Fin d → ∀ t, TangentSpace I (γ t)) (hParallel : ∀ i, cov.IsParallelOn γ (Icc a b) (F i))
    (J : ∀ t, TangentSpace I (γ t))
    (hJ : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s ↦ (⟨γ s, J s⟩ : TangentBundle I M)) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s ↦ (⟨γ s, cov.covDerivWithin γ (Icc a b) J s⟩ : TangentBundle I M)) (Icc a b) t)
    (hEquation : ∀ t ∈ Icc a b,
      cov.covDerivWithin γ (Icc a b) (cov.covDerivWithin γ (Icc a b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (J t))
    (hDimension : ∀ t ∈ Icc a b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc a b) t).2))
    (hGram : ∀ t ∈ Icc a b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc a b, ∀ i, pseudoInner ℝ (velocityWithin I γ (Icc a b) t).2 (F i t) = 0)
    (hTransverse : ∀ t ∈ Icc a b, pseudoInner ℝ (velocityWithin I γ (Icc a b) t).2 (J t) = 0) :
    PointScreenJacobiEquation (hawkingPenroseScreenTidal cov γ a b F) a b
      (fun t i ↦ -pseudoInner ℝ (J t) (F i t))
      (fun t i ↦ -pseudoInner ℝ (cov.covDerivWithin γ (Icc a b) J t) (F i t)) := by
  sorry

variable (γ : ℝ → M) (F : Fin d → ∀ t, TangentSpace I (γ t))

local notation "tidal" => (fun t : ℝ ↦ Matrix.of (fun i j ↦
  -pseudoInner ℝ (cov.tidalMap (γ t) (TotalSpace.snd (velocity I γ t)) (F j t)) (F i t)))

/-- Negative trace for normalized vertex screen Jacobi fields forces a
    chronological shortcut from the original vertex. No smooth endpoint
    cut or moving source is used. -/
theorem hawking_penrose_null_exit_of_vertex_screen_jacobi_trace
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hγ : cov.IsGeodesicOn γ univ) (hInterior : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : (velocity I γ 0).2 ∈ o.coneStructure.cone (γ 0))
    (hParallel : ∀ i, cov.IsParallelOn γ univ (F i))
    (hGram : ∀ i j, pseudoInner ℝ (F i 0) (F j 0) = if i = j then -1 else 0)
    (hOrthogonal : ∀ i, pseudoInner ℝ (F i 0) (velocity I γ 0).2 = 0)
    {a : ℝ} (ha : 0 < a)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation tidal 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t, a ≤ t → 0 ≤ trace (tidal t))
    (hNegative : (∑ i, U i a i) < 0) :
    ∃ b > a, o.coneStructure.ChronoLT (γ 0) (γ b) := by
  sorry

end Lorentzian

section SprayInChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- A column of the vertex Jacobi matrix comes from the differential of the
    point exponential applied to an initial screen vector. Its initial slope
    is the corresponding coordinate vector of the parallel screen frame. -/
theorem hawking_penrose_vertex_screen_jacobi_column
    [IsLorentzian I M] (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) {b : ℝ} (hb : 0 < b)
    (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) {γ : ℝ → M}
    (hCurve : (fun t ↦ (maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) t).proj) = γ)
    (F : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (F i))
    (hDimension : ∀ t ∈ Icc (0 : ℝ) b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc 0 b) t).2))
    (hGram : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (F i t) = 0)
    (i : Fin d) (hInitial : (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, w⟩) :
    ∃ J : ∀ t, TangentSpace I (γ t),
      let y (t : ℝ) (j : Fin d) := -pseudoInner ℝ (J t) (F j t)
      let v (t : ℝ) (j : Fin d) := -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 b) J t) (F j t)
      PointScreenJacobiEquation (hawkingPenroseScreenTidal cov γ 0 b F) 0 b y v ∧
      y 0 = 0 ∧ v 0 = Pi.single i 1 ∧
      ∀ t ∈ Icc (0 : ℝ) b, (⟨γ t, J t⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • w)⟩ := by
  sorry

/-- A nonzero angular mode whose point-exponential differential has zero
    screen class at an interior parameter gives an actual chronological
    shortcut to every later event inside the chosen affine window. -/
theorem hawking_penrose_null_exit_of_vertex_exponential_screen_hit
    [IsLorentzian I M] {o : TimeOrientation I M}
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) (hAngular : pseudoInner ℝ k w = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩)
    {γ : ℝ → M}
    (hCurve : (fun t ↦ (maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) t).proj) = γ)
    (hFuture : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0))
    (F : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (F i))
    (hDimension : ∀ t ∈ Icc (0 : ℝ) b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc 0 b) t).2))
    (hGram : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (F i t) = 0)
    (hNonzero : ∃ i, ∃ f : TangentSpace I p,
      (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, f⟩ ∧ pseudoInner ℝ w f ≠ 0)
    (hHit : ∃ v : TangentSpace I (γ a),
      (⟨γ a, v⟩ : TangentBundle I M) =
        ⟨cov.expAt p (a • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (a • k) (a • w)⟩ ∧
      ∀ i, pseudoInner ℝ v (F i a) = 0) :
    o.coneStructure.ChronoLT (γ 0) (γ b) := by
  sorry

/-- On a complete null ray define the regular Jacobi expansion by
    `trace(U A⁻¹)`, with `A` the vertex Jacobi matrix and `U` its covariant
    slope matrix. A negative value gives chronological exit under null
    Ricci convergence, using the fixed-vertex variation. -/
theorem hawking_penrose_vertex_exponential_optical_trace
    [IsLorentzian I M] {o : TimeOrientation I M}
    (hcov : cov.IsPseudoLeviCivitaConnection) {p : M} (k : TangentSpace I p)
    {a : ℝ} (ha : 0 < a) (hDomain : a ∈ cov.geodesicDomain ⟨p, k⟩)
    {γ : ℝ → M} (hCurve : cov.maximalGeodesic ⟨p, k⟩ = γ)
    (hGeo : cov.IsGeodesicOn γ univ)
    (hFuture : (velocity I γ 0).2 ∈ o.coneStructure.cone (γ 0))
    (F : Fin d → ∀ t, TangentSpace I (γ t)) (W : Fin d → TangentSpace I p)
    (hInitial : ∀ i, (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, W i⟩)
    (hParallel : ∀ i, cov.IsParallelOn γ univ (F i))
    (hNull : ∀ t, pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2 = 0)
    (hDimension : Module.finrank ℝ E = d + 2)
    (hScreenDimension : ∀ t ∈ Icc (0 : ℝ) a,
      d = Module.finrank ℝ (NullScreen (velocity I γ t).2))
    (hGram : ∀ i j, pseudoInner ℝ (F i 0) (F j 0) = if i = j then -1 else 0)
    (hOrth : ∀ i, pseudoInner ℝ (F i 0) (velocity I γ 0).2 = 0)
    (hRicci : ∀ t, a ≤ t → 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2) :
    ∃ J : Fin d → ∀ t, TangentSpace I (γ t),
      (∀ i t, t ∈ Icc (0 : ℝ) a → (⟨γ t, J i t⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k),
          mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • W i)⟩) ∧
      let A : Matrix (Fin d) (Fin d) ℝ := fun j i ↦ -pseudoInner ℝ (J i a) (F j a)
      let U : Matrix (Fin d) (Fin d) ℝ :=
        fun j i ↦ -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 a) (J i) a) (F j a)
      ∀ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 → Matrix.trace (U * R) < 0 →
        ∃ b > a, o.coneStructure.ChronoLT (γ 0) (γ b) := by
  sorry

end SprayInChart

end Coelestis.GeneralRelativity
