import CoelestisStatements.GeneralRelativity.NullCutAtlasFamilyArea
import CoelestisStatements.GeneralRelativity.NullCutVariableGraphAreaAssembly

/-!
# GR-27 · Actual graph-cut area across a compatible ambient atlas

The ambient coordinate transition preserves the metric induced by the actual
derivative of a cut map. In a supplied smooth atlas of null generator families,
each endpoint admits a local graph map in the chart chosen at the base label.
Screen orthogonality carries across the overlaps and cancels the generator
component of the derivative of a variable cut time. The integrated graph
areas can then be compared by the existing atlas generator-family result.

The atlas chart domains cover each future ray, the on-overlap family and
metric transition laws are supplied, the later parameter is differentiable,
and both endpoint densities are integrable against a common label measure.
Causal event-horizon construction, new generators, and global identification
of the parametrized integrals with cut image area are separate geometric steps.
Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, §2, doi:10.1007/BF01877517, provides the horizon-area context.

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix Lightlike Filter
open scoped ContDiff Topology

namespace Coelestis.GeneralRelativity

/-- Changing the ambient coordinates by a differentiable transition with
the metric tensor pullback law preserves the actual cut Gram metric. -/
theorem null_cut_graph_metric_ambient_chart_invariant {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    {cut₁ cut₂ : (ι → ℝ) → Fin n → ℝ} {ξ : (Fin n → ℝ) → Fin n → ℝ}
    {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} {y : ι → ℝ}
    (hCut : DifferentiableAt ℝ cut₁ y)
    (hξ : HasFDerivAt ξ (Matrix.mulVecLin P).toContinuousLinearMap (cut₁ y))
    (hChange : cut₂ =ᶠ[𝓝 y] fun z => ξ (cut₁ z))
    (hMetric : g₁ (cut₁ y) = Pᵀ * g₂ (ξ (cut₁ y)) * P) :
    nullCutGraphMetric g₂ cut₂ y = nullCutGraphMetric g₁ cut₁ y := by
  sorry

/-- The areas of the actual endpoint graph cuts are ordered under the regular
atlas generator hypotheses, with the ambient chart chosen at each base label. -/
theorem null_cut_graph_area_le_of_atlas_generator_family {n : ℕ} {K : Type*}
    {g : K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : K → Set (Fin n → ℝ)}
    {v : K → (Fin n → ℝ) → Fin n → ℝ} {φ : K → K → (Fin n → ℝ) → Fin n → ℝ}
    {dφ : K → K → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hgL : ∀ i, IsLorentzianCoordMetric (g i) (U i))
    (hv : ∀ i a, ContDiffOn ℝ ∞ (fun y => v i y a) (U i))
    (hgeo : ∀ i, ∀ y ∈ U i, ∀ d, ∑ c, v i y c * covD (g i) (v i) d c y = 0)
    (hnull : ∀ i, ∀ y ∈ U i, v i y ⬝ᵥ (g i y *ᵥ v i y) = 0)
    (hφ : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      HasFDerivAt (φ i j) (Matrix.mulVecLin (dφ i j y)).toContinuousLinearMap y)
    (hMetricChange : ∀ i j, ∀ y ∈ U i, φ i j y ∈ U j →
      g i y = (dφ i j y)ᵀ * g j (φ i j y) * dφ i j y)
    (hn : 2 < n) {ι : Type*} [Fintype ι] [DecidableEq ι] (hDim : Fintype.card ι + 2 = n)
    [MeasurableSpace (ι → ℝ)] (μ : Measure (ι → ℝ))
    (D : K → Set ((ι → ℝ) × ℝ)) (F : K → (ι → ℝ) × ℝ → Fin n → ℝ)
    (t : (ι → ℝ) → ℝ) (ht : Differentiable ℝ t) (i₀ i₁ : (ι → ℝ) → K) (hLater : ∀ y, 0 ≤ t y)
    (hDOpen : ∀ i, IsOpen (D i)) (hF : ∀ i, ContDiffOn ℝ 2 (F i) (D i))
    (hCover : ∀ y s, 0 ≤ s → ∃ i, (y, s) ∈ D i)
    (hFirstChart : ∀ y, (y, 0) ∈ D (i₀ y)) (hLaterChart : ∀ y, (y, t y) ∈ D (i₁ y))
    (hFU : ∀ i, ∀ p ∈ D i, F i p ∈ U i)
    (hFlow : ∀ i y s, (y, s) ∈ D i → HasDerivAt (fun r => F i (y, r)) (v i (F i (y, s))) s)
    (hFamilyChange : ∀ i j p, p ∈ D i → p ∈ D j → F j p = φ i j (F i p))
    (hTangent : ∀ y i s, (y, s) ∈ D i → 0 ≤ s → v i (F i (y, s)) ≠ 0)
    (hRotationFree : ∀ y i s, (y, s) ∈ D i → 0 ≤ s → rotation (g i) (v i) (F i (y, s)) = 0)
    (hNullEnergy : ∀ y i s, (y, s) ∈ D i → 0 ≤ s →
      0 ≤ ∑ a, ∑ b, ricci (g i) a b (F i (y, s)) * v i (F i (y, s)) a * v i (F i (y, s)) b)
    (hScreenNull : ∀ y,
      (Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *ᵥ
        (g (i₀ y) (F (i₀ y) (y, 0)) *ᵥ v (i₀ y) (F (i₀ y) (y, 0))) = 0)
    (hFirstPositive : ∀ y,
      0 < ((Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a)ᵀ *
        g (i₀ y) (F (i₀ y) (y, 0)) *
        Matrix.of fun a A => fderiv ℝ (F (i₀ y)) (y, 0) (Pi.single A 1, 0) a).det)

    (hFirstArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det) μ)
    (hLaterArea : Integrable (fun y => Real.sqrt
      (nullCutGraphMetric (g (i₁ y)) (fun z => F (i₁ y) (z, t z)) y).det) μ) :
    (∫ y, Real.sqrt (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det ∂μ) ≤
      ∫ y, Real.sqrt (nullCutGraphMetric (g (i₁ y)) (fun z => F (i₁ y) (z, t z)) y).det ∂μ := by
  sorry

end Coelestis.GeneralRelativity
