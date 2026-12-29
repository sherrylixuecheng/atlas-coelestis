import Coelestis.GeneralRelativity.NullCutVariableGraphAreaAssembly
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
  have hDerivative : fderiv ℝ cut y = (fderiv ℝ chart (ψ y)).comp (fderiv ℝ ψ y) :=
    hFactor.fderiv_eq.trans (fderiv_comp y hChart hψ)
  have hValue : cut y = chart (ψ y) := hFactor.eq_of_nhds
  have hMatrix (f : (ι → ℝ) → Fin n → ℝ) (z : ι → ℝ) :
      (Matrix.of fun a A => fderiv ℝ f z (Pi.single A 1) a) =
        LinearMap.toMatrix' (fderiv ℝ f z).toLinearMap := by
    ext a A
    exact (LinearMap.toMatrix'_apply _ a A).symm
  dsimp only
  unfold nullCutGraphMetric
  simp only [hMatrix]
  rw [hDerivative, hValue, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp,
    transpose_mul]
  simp only [Matrix.mul_assoc]

/-- The area density of the actual cut equals the chart density times the
absolute Jacobian of the label transition. -/
theorem null_cut_chart_density_reparam {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    {cut chart : (ι → ℝ) → Fin n → ℝ} {ψ : (ι → ℝ) → ι → ℝ} {y : ι → ℝ}
    (hFactor : cut =ᶠ[𝓝 y] chart ∘ ψ)
    (hChart : DifferentiableAt ℝ chart (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    Real.sqrt (nullCutGraphMetric g cut y).det =
      |(fderiv ℝ ψ y).det| * Real.sqrt (nullCutGraphMetric g chart (ψ y)).det := by
  let D := LinearMap.toMatrix' (fderiv ℝ ψ y).toLinearMap
  have hD : D.det = (fderiv ℝ ψ y).det := LinearMap.det_toMatrix' _
  have hGram : nullCutGraphMetric g cut y = Dᵀ * nullCutGraphMetric g chart (ψ y) * D :=
    null_cut_chart_metric_reparam g hFactor hChart hψ
  rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show D.det * (nullCutGraphMetric g chart (ψ y)).det * D.det =
    D.det ^ 2 * (nullCutGraphMetric g chart (ψ y)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, hD]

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
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA.measurableSet
    (fun y hy => (hψ y hy).hasFDerivAt.hasFDerivWithinAt) hInj]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hA.measurableSet] with y hy
  have hLocal : cut =ᶠ[𝓝 y] chart ∘ ψ := by
    filter_upwards [hA.mem_nhds hy] with z hz
    exact hFactor hz
  change ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g cut y).det) =
    ENNReal.ofReal |(fderiv ℝ ψ y).det| *
      ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g chart (ψ y)).det)
  rw [null_cut_chart_density_reparam g hLocal (hChart y hy) (hψ y hy),
    ENNReal.ofReal_mul (abs_nonneg _)]

end Coelestis.GeneralRelativity
