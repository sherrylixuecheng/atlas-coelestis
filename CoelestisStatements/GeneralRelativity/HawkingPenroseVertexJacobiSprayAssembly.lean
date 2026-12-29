import PseudoRiemannian.ToMathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.GeodesicVariation
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Variation.NullChart
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex

/-!
# GR-14 · Vertex Jacobi equation from the geodesic spray

Linearize the actual spray and read its derivative in a tangent chart.
The Christoffel and curvature formulas give intrinsic covariant
differentiation along the ray. The Gauss lemma gives transversality
from the initial angular orthogonality. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Bundle Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

section CoordinateJacobi

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinate Jacobi equation obtained from the linearized geodesic
    equation. The coordinate representative of the first covariant derivative is
    `w + Γ(T,y)`; differentiating it requires only the first derivative of Γ. -/
theorem hawking_penrose_hasDerivWithinAt_coordinate_jacobi
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x T y w : ℝ → V} {t : ℝ} {s : Set ℝ}
    (hSymm : ∀ᶠ z in 𝓝 (x t), ∀ u v, g z u v = g z v u)
    (hΓ : DifferentiableAt ℝ (christoffel g) (x t))
    (hx : HasDerivWithinAt x (T t) s t)
    (hT : HasDerivWithinAt T (-christoffel g (x t) (T t) (T t)) s t)
    (hy : HasDerivWithinAt y (w t) s t)
    (hw : HasDerivWithinAt w
      (-(fderiv ℝ (christoffel g) (x t) (y t) (T t) (T t)) -
        christoffel g (x t) (w t) (T t) - christoffel g (x t) (T t) (w t)) s t) :
    HasDerivWithinAt (fun u ↦ w u + christoffel g (x u) (T u) (y u))
      (-christoffel g (x t) (T t) (w t + christoffel g (x t) (T t) (y t)) -
        riemannInChartLM g (x t) (T t) (T t) (y t)) s t := by
  sorry

/-- The coordinate Jacobi equation obtained from the linearized geodesic
    equation. The coordinate representative of the first covariant derivative is
    `w + Γ(T,y)`; differentiating it requires only the first derivative of Γ. -/
theorem hawking_penrose_hasDerivAt_coordinate_jacobi
    {g : V → V →L[ℝ] V →L[ℝ] ℝ} {x T y w : ℝ → V} {t : ℝ}
    (hSymm : ∀ᶠ z in 𝓝 (x t), ∀ u v, g z u v = g z v u)
    (hΓ : DifferentiableAt ℝ (christoffel g) (x t))
    (hx : HasDerivAt x (T t) t)
    (hT : HasDerivAt T (-christoffel g (x t) (T t) (T t)) t)
    (hy : HasDerivAt y (w t) t)
    (hw : HasDerivAt w
      (-(fderiv ℝ (christoffel g) (x t) (y t) (T t) (T t)) -
        christoffel g (x t) (w t) (T t) - christoffel g (x t) (T t) (w t)) t) :
    HasDerivAt (fun s ↦ w s + christoffel g (x s) (T s) (y s))
      (-christoffel g (x t) (T t) (w t + christoffel g (x t) (T t) (y t)) -
        riemannInChartLM g (x t) (T t) (T t) (y t)) t := by
  sorry

end CoordinateJacobi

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

/-- The fibre component of the actual geodesic spray in a fixed induced
    tangent chart is minus the Christoffel quadratic form in its velocity. -/
theorem hawking_penrose_snd_geodesicSpray_in_chart
    (hcov : cov.IsPseudoLeviCivitaConnection) (ξ₀ : TangentBundle I M) {z : E × E}
    (hz : z ∈ (extChartAt I.tangent ξ₀).target) :
    (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray z).2 =
      -christoffel (metricInChart I ξ₀.proj) z.1 z.2 z.2 := by
  sorry

/-- The derivative of the fibre component of the actual geodesic spray
    in the chart at its initial tangent event. -/
theorem hawking_penrose_snd_linearized_geodesicSpray
    (hcov : cov.IsPseudoLeviCivitaConnection) (ξ₀ : TangentBundle I M) (w : E × E)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I ξ₀.proj))
      (extChartAt I.tangent ξ₀ ξ₀).1) :
    let z := extChartAt I.tangent ξ₀ ξ₀
    let Γ := christoffel (metricInChart I ξ₀.proj)
    (fderivWithin ℝ (VectorField.writtenInExtChartAt I.tangent ξ₀ cov.geodesicSpray)
      (range I.tangent) z w).2 =
        -(fderiv ℝ Γ z.1 w.1 z.2 z.2) - Γ z.1 w.2 z.2 - Γ z.1 z.2 w.2 := by
  sorry

/-- For the pinned variational derivative of an actual geodesic spray family,
    both coordinates satisfy the linearized Christoffel system in the
    induced chart fixed at the observation event. -/
theorem hawking_penrose_geodesic_variation_linearized_chart_system
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I (Φ s₀ t).proj))
      (extChartAt I.tangent (Φ s₀ t) (Φ s₀ t)).1) :
    let ξ := Φ s₀ t
    let z := extChartAt I.tangent ξ ξ
    let Γ := christoffel (metricInChart I ξ.proj)
    ∃ Z : ℝ → ℝ →L[ℝ] E × E,
      (∀ᶠ τ in 𝓝[Icc a b] t,
        HasFDerivWithinAt (fun s ↦ extChartAt I.tangent ξ (Φ s τ)) (Z τ) A s₀) ∧
      (∀ᶠ τ in 𝓝[Icc a b] t, HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ) ∧
      HasDerivWithinAt (fun τ ↦ (Z τ 1).2)
        (-(fderiv ℝ Γ z.1 (Z t 1).1 z.2 z.2) -
          Γ z.1 (Z t 1).2 z.2 - Γ z.1 z.2 (Z t 1).2) (Icc a b) t := by
  sorry

/-- The actual variational derivative of a geodesic spray family satisfies
    the coordinate Jacobi equation at the observation event. No twice
    differentiable two-parameter geodesic variation is required. -/
theorem hawking_penrose_geodesic_variation_coordinate_jacobi
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b t : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (ht : t ∈ Icc a b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀)
    (hΓ : DifferentiableAt ℝ (christoffel (metricInChart I (Φ s₀ t).proj))
      (extChartAt I.tangent (Φ s₀ t) (Φ s₀ t)).1) :
    let ξ := Φ s₀ t
    let X := fun τ ↦ (extChartAt I.tangent ξ (Φ s₀ τ)).1
    let T := fun τ ↦ (extChartAt I.tangent ξ (Φ s₀ τ)).2
    let g := metricInChart I ξ.proj
    let Γ := christoffel g
    ∃ Z : ℝ → ℝ →L[ℝ] E × E,
      (∀ᶠ τ in 𝓝[Icc a b] t,
        HasFDerivWithinAt (fun s ↦ extChartAt I.tangent ξ (Φ s τ)) (Z τ) A s₀) ∧
      (∀ᶠ τ in 𝓝[Icc a b] t, HasDerivWithinAt (fun u ↦ (Z u 1).1) (Z τ 1).2 (Icc a b) τ) ∧
      let y := fun u ↦ (Z u 1).1
      let w := fun u ↦ (Z u 1).2
      let q := fun u ↦ w u + Γ (X u) (T u) (y u)
      HasDerivWithinAt q
        (-Γ (X t) (T t) (q t) - riemannInChartLM g (X t) (T t) (T t) (y t))
        (Icc a b) t := by
  sorry

/-- A linear perturbation of the initial velocity through one vertex is
    an actual differentiable geodesic spray family on every fixed central
    window. Nearby rays need only exist on the window. Their transverse
    base differential is the differential of the point exponential. -/
theorem hawking_penrose_vertex_spray_variation
    {p : M} (k w : TangentSpace I p) {b : ℝ} (hb : 0 ≤ b)
    (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) :
    let v (r : ℝ) : TangentBundle I M := ⟨p, k + r • w⟩
    let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray (v r) t
    (∀ᶠ r in 𝓝 (0 : ℝ), IsMIntegralCurveOn (Φ r) cov.geodesicSpray (Icc 0 b)) ∧
    (∀ t ∈ Icc (0 : ℝ) b, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ Φ r t) 0) ∧
    (∀ t ∈ Icc (0 : ℝ) b,
      (⟨(Φ 0 t).proj, mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • w)⟩) := by
  sorry

/-- Read a coordinate Jacobi derivative back into the intrinsic second
    covariant derivative. The local chart must read the actual first
    covariant derivative along the curve. -/
theorem hawking_penrose_intrinsic_jacobi_of_chart_derivative
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {x₀ : M}
    (hx : γ t ∈ (chartAt H x₀).source) (hs : UniqueDiffWithinAt ℝ s t)
    (J : ∀ u, TangentSpace I (γ u))
    (hD : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, cov.covDerivWithin γ s J u⟩ : TangentBundle I M)) s t)
    (hCoordinate :
      let e := trivializationAt E (TangentSpace I) x₀
      let g := metricInChart I x₀
      let x := extChartAt I x₀ (γ t)
      let k := e.continuousLinearMapAt ℝ (γ t) (velocityWithin I γ s t).2
      let q := fun u ↦ e.continuousLinearMapAt ℝ (γ u) (cov.covDerivWithin γ s J u)
      HasDerivWithinAt q
        (-christoffel g x k (q t) - riemannInChartLM g x k k
          (e.continuousLinearMapAt ℝ (γ t) (J t))) s t) :
    cov.covDerivWithin γ s (cov.covDerivWithin γ s J) t =
      -cov.tidalMap (γ t) (velocityWithin I γ s t).2 (J t) := by
  sorry

/-- An actual geodesic spray variation has an intrinsic Jacobi field. Its
    first covariant derivative is differentiable in the affine parameter
    and its second is minus the tidal acceleration. This uses only the
    first-order variational equation of the `C¹` spray. -/
theorem hawking_penrose_intrinsic_jacobi_of_geodesic_variation
    {Φ : ℝ → ℝ → TangentBundle I M} {A : Set ℝ} {s₀ a b : ℝ}
    (hcov : cov.IsPseudoLeviCivitaConnection) (hs₀ : s₀ ∈ A) (hA : UniqueDiffWithinAt ℝ A s₀)
    (hab : a < b)
    (hΦ : ∀ᶠ s in 𝓝[A] s₀, IsMIntegralCurveOn (Φ s) cov.geodesicSpray (Icc a b))
    (hd : ∀ τ ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent (fun s ↦ Φ s τ) A s₀) :
    let γ := fun τ ↦ (Φ s₀ τ).proj
    let J (τ : ℝ) := mfderivWithin 𝓘(ℝ) I (fun s ↦ (Φ s τ).proj) A s₀
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) s₀).symm 1)
    ∀ t ∈ Icc a b,
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, cov.covDerivWithin γ (Icc a b) J u⟩ : TangentBundle I M)) (Icc a b) t ∧
      cov.covDerivWithin γ (Icc a b) (cov.covDerivWithin γ (Icc a b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (J t) := by
  sorry

/-- Differentiate the actual exponential in an angular direction. Along the
    radial geodesic this is a transverse intrinsic Jacobi field, with zero
    vertex value and the angular variation vector as its initial derivative. -/
theorem hawking_penrose_vertex_intrinsic_jacobi
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) (hAngular : pseudoInner ℝ k w = 0)
    {b : ℝ} (hb : 0 < b) (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) :
    let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + r • w⟩ : TangentBundle I M) t
    let γ (t : ℝ) := (Φ 0 t).proj
    let J (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
    (⟨γ 0, J 0⟩ : TangentBundle I M) = ⟨p, 0⟩ ∧
    (⟨γ 0, cov.covDerivWithin γ (Icc 0 b) J 0⟩ : TangentBundle I M) = ⟨p, w⟩ ∧
    ∀ t ∈ Icc (0 : ℝ) b,
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, J u⟩ : TangentBundle I M)) (Icc 0 b) t ∧
      MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun u ↦ (⟨γ u, cov.covDerivWithin γ (Icc 0 b) J u⟩ : TangentBundle I M)) (Icc 0 b) t ∧
      cov.covDerivWithin γ (Icc 0 b) (cov.covDerivWithin γ (Icc 0 b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc 0 b) t).2 (J t) ∧
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (J t) = 0 := by
  sorry

end SprayInChart

end Coelestis.GeneralRelativity
