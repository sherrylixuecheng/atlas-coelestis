import Coelestis.GeneralRelativity.NullCutAtlasGraphAreaAssembly
import Coelestis.GeneralRelativity.NullCutChartMetricAreaAssembly
import Coelestis.GeneralRelativity.NullCutSmoothClockAssembly

/-!
# GR-27 · From actual old generator cuts to a containing later chart region

The first cohort occupies an open label region. Its transported graph in a
later ambient chart is supplied as a differentiable, injective reparametrization
of a physical cut chart. The actual metric factorization gives the Jacobian
area relation. Inclusion of the transported image in the full later region
then gives the comparison with the full later chart area, allowing a larger
region with additional generators.

For the regular atlas application, fixed transverse clock levels give a
differentiable hit time. Applying the atlas graph comparison to each Dirac
label measure derives the pointwise density comparison. Chart change of
variables and monotonicity of the nonnegative integral then give the stated
area inequality. The chart factorization, injectivity, and coverage of the
old image by the later region are supplied. Global event-horizon
construction and identification of such chart regions remain separate.
Hawking, *Black Holes in General Relativity*, Commun. Math. Phys. 25 (1972),
152–166, §2, doi:10.1007/BF01877517, provides the horizon-area context.

Catalogue id: GR-27.
-/

set_option autoImplicit false

open Set MeasureTheory MeasureTheory.Measure Matrix Lightlike
open scoped ContDiff ENNReal

namespace Coelestis.GeneralRelativity

/-- A first-cohort area density bounded by the transported old graph density
has total area at most the actual area of any containing later chart region. -/
theorem null_cut_later_chart_area_le_of_density_le {n : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℝ)] [BorelSpace (ι → ℝ)]
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ]
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (firstDensity : (ι → ℝ) → ℝ≥0∞)
    {old chart : (ι → ℝ) → Fin n → ℝ} {ψ : (ι → ℝ) → ι → ℝ}
    {A B : Set (ι → ℝ)} (hA : IsOpen A) (hFactor : EqOn old (chart ∘ ψ) A)
    (hChart : ∀ y ∈ A, DifferentiableAt ℝ chart (ψ y))
    (hψ : ∀ y ∈ A, DifferentiableAt ℝ ψ y) (hInj : InjOn ψ A)
    (hCoverage : ψ '' A ⊆ B)
    (hDensity : ∀ y ∈ A, firstDensity y ≤
      ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g old y).det)) :
    (∫⁻ y in A, firstDensity y ∂μ) ≤
      ∫⁻ z in B, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g chart z).det) ∂μ := by
  calc
    (∫⁻ y in A, firstDensity y ∂μ) ≤
        ∫⁻ y in A, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g old y).det) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA.measurableSet] with y hy
      exact hDensity y hy
    _ = ∫⁻ z in ψ '' A, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g chart z).det) ∂μ :=
      null_cut_chart_metric_area_reparam μ g hA hFactor hChart hψ hInj
    _ ≤ ∫⁻ z in B, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric g chart z).det) ∂μ :=
      lintegral_mono_set hCoverage

/-- The actual first-cohort area is bounded by the area of the full later
chart region when that region contains the transported old graph image. -/
theorem null_cut_atlas_first_area_le_of_later_chart_coverage {n : ℕ} {K : Type*}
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
    [MeasurableSpace (ι → ℝ)] [BorelSpace (ι → ℝ)]
    (μ : Measure (ι → ℝ)) [IsAddHaarMeasure μ]
    (D : K → Set ((ι → ℝ) × ℝ)) (F : K → (ι → ℝ) × ℝ → Fin n → ℝ)
    (clock : ((ι → ℝ) × ℝ) → ℝ) (hClock : ContDiff ℝ 1 clock)
    (level : ℝ) (t : (ι → ℝ) → ℝ) (i₀ i₁ : (ι → ℝ) → K)
    (hClockStrict : ∀ y, StrictMono (fun s => clock (y, s)))
    (hClockHit : ∀ y, clock (y, t y) = level)
    (hClockTransverse : ∀ y, fderiv ℝ clock (y, t y) (0, 1) ≠ 0)
    (hLater : ∀ y, 0 ≤ t y)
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
    (j : K) (chart : (ι → ℝ) → Fin n → ℝ) (ψ : (ι → ℝ) → ι → ℝ)
    (A B : Set (ι → ℝ)) (hA : IsOpen A) (hSelected : ∀ y ∈ A, i₁ y = j)
    (hFactor : EqOn (fun y => F j (y, t y)) (chart ∘ ψ) A)
    (hChart : ∀ y ∈ A, DifferentiableAt ℝ chart (ψ y))
    (hψ : ∀ y ∈ A, DifferentiableAt ℝ ψ y) (hInj : InjOn ψ A)
    (hCoverage : ψ '' A ⊆ B) :
    (∫⁻ y in A, ENNReal.ofReal (Real.sqrt
      (nullCutGraphMetric (g (i₀ y)) (fun z => F (i₀ y) (z, 0)) y).det) ∂μ) ≤
      ∫⁻ z in B, ENNReal.ofReal (Real.sqrt (nullCutGraphMetric (g j) chart z).det) ∂μ := by
  have ht := (null_cut_fixed_clock_hit_contDiff clock hClock level t hClockStrict
    hClockHit hClockTransverse).differentiable one_ne_zero
  refine null_cut_later_chart_area_le_of_density_le μ (g j) _ hA hFactor hChart hψ hInj hCoverage ?_
  intro y hy
  apply ENNReal.ofReal_le_ofReal
  have hFirst : Integrable (fun x => Real.sqrt
      (nullCutGraphMetric (g (i₀ x)) (fun z => F (i₀ x) (z, 0)) x).det) (Measure.dirac y) :=
    integrable_dirac (by simp)
  have hOld : Integrable (fun x => Real.sqrt
      (nullCutGraphMetric (g (i₁ x)) (fun z => F (i₁ x) (z, t z)) x).det) (Measure.dirac y) :=
    integrable_dirac (by simp)
  have hCompare := null_cut_graph_area_le_of_atlas_generator_family hgL hv hgeo hnull hφ
    hMetricChange hn hDim (Measure.dirac y) D F t ht i₀ i₁ hLater hDOpen hF hCover hFirstChart
    hLaterChart hFU hFlow hFamilyChange hTangent hRotationFree hNullEnergy hScreenNull
    hFirstPositive hFirst hOld
  simpa only [integral_dirac, hSelected y hy] using hCompare

end Coelestis.GeneralRelativity
