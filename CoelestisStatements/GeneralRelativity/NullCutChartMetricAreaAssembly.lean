import CoelestisStatements.GeneralRelativity.NullCutVariableGraphAreaAssembly
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# GR-27 · Cut area under an injective change of label coordinates

For a parametrized cut `cut = chart ∘ ψ` near a point, the actual metric
pullback of `cut` is the congruence of the chart metric by the derivative of
`ψ`. The square root of the Gram determinant therefore transforms by the
absolute Jacobian. On an open label region where the factorization holds and
`ψ` is injective, change of variables identifies the two coordinate area
integrals. In particular, the density relation used in
`NullCutChartJacobian` follows from the actual chart factorization.

The ambient metric is supplied in the same regular coordinate chart for both
maps. The construction of cut charts, global causal horizon coverage, and
intrinsic manifold area beyond such coordinate transitions are separate.
Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, §2, is the background reference for the horizon area problem.

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Filter Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace Coelestis.GeneralRelativity

/-- The actual pullback metric transforms by congruence under a local
differentiable change of cut labels. -/
theorem null_cut_chart_metric_reparam {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {cut chart : (ι → ℝ) → Fin n → ℝ} {ψ : (ι → ℝ) → ι → ℝ} {y : ι → ℝ}
    (hFactor : cut =ᶠ[𝓝 y] chart ∘ ψ)
    (hChart : DifferentiableAt ℝ chart (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    let D := LinearMap.toMatrix' (fderiv ℝ ψ y).toLinearMap
    nullCutGraphMetric g cut y = Dᵀ * nullCutGraphMetric g chart (ψ y) * D := by
  sorry

/-- The area density of the actual cut equals the chart density times the
absolute Jacobian of the label transition. -/
theorem null_cut_chart_density_reparam {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {cut chart : (ι → ℝ) → Fin n → ℝ} {ψ : (ι → ℝ) → ι → ℝ} {y : ι → ℝ}
    (hFactor : cut =ᶠ[𝓝 y] chart ∘ ψ)
    (hChart : DifferentiableAt ℝ chart (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    Real.sqrt (nullCutGraphMetric g cut y).det =
      |(fderiv ℝ ψ y).det| * Real.sqrt (nullCutGraphMetric g chart (ψ y)).det := by
  sorry

/-- The actual Gram areas computed in the two label coordinates agree over
an open region and its injective image, with the same coordinate Haar
normalization. -/
theorem null_cut_chart_metric_area_reparam {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (ι → ℝ)] [BorelSpace (ι → ℝ)]
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {cut chart : (ι → ℝ) → Fin n → ℝ} {ψ : (ι → ℝ) → ι → ℝ} {A : Set (ι → ℝ)}
    (hA : IsOpen A) (hFactor : EqOn cut (chart ∘ ψ) A)
    (hChart : ∀ y ∈ A, DifferentiableAt ℝ chart (ψ y))
    (hψ : ∀ y ∈ A, DifferentiableAt ℝ ψ y) (hInj : InjOn ψ A) :
    (∫⁻ y in A, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g cut y).det) ∂μ) =
      ∫⁻ z in ψ '' A, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g chart z).det) ∂μ := by
  sorry

end Coelestis.GeneralRelativity
