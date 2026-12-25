import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Probability.Moments.SubGaussian
import CoelestisStatements.CriticalPhenomena.FSSGaussianDomination

/-!
# CP-39 · Finite-volume infrared bounds given Gaussian domination

The Fröhlich–Simon–Spencer second-moment estimate follows by comparing the
cumulant-generating function of a bond observable with its quadratic Gaussian
majorant. The supplied data are a probability measure on configurations, an
oriented finite edge family, real spin components, a bond field, and a
sub-Gaussian MGF bound with parameter equal to the squared bond norm times the
inverse interaction strength. For a positive Laplacian eigenmode in weak form,
testing with the spins and with the mode itself gives an inverse-eigenvalue bound.

For the O(N) Gibbs measure on an even periodic box the domination hypothesis is
discharged by the Gaussian-domination module `FSSGaussianDomination` (CP-61.4), giving
`fssTorusGibbs_bondSecondMoment_le` and `fssTorusGibbs_modeSecondMoment_le`. A lattice
Laplacian spectrum and the thermodynamic-limit argument are outside this finite-volume
version.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal BigOperators

namespace Coelestis.CriticalPhenomena

/-- Pair an oriented bond field with spin differences. The component index can
be `Fin N` for an `N`-component spin. -/
noncomputable def fssBondObservable {Ω V E K : Type*} [Fintype E] [Fintype K]
    (tail head : E → V) (spin : Ω → V → K → ℝ) (field : E → K → ℝ) (ω : Ω) : ℝ :=
  ∑ e, ∑ k, field e k * (spin ω (head e) k - spin ω (tail e) k)

/-- Squared Euclidean norm of the oriented bond field. -/
noncomputable def fssBondNormSq {E K : Type*} [Fintype E] [Fintype K]
    (field : E → K → ℝ) : ℝ≥0 :=
  ⟨∑ e, ∑ k, field e k ^ 2, Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- The bond-field second moment bound from Gaussian domination, in the
normalization of Fröhlich–Simon–Spencer (1976), equations (2.1) and (2.2).
The coefficient `invJ` is the inverse coupling in the dimensionless Gibbs
exponent. The probability law and its Gaussian domination are hypotheses. -/
theorem fssBondSecondMoment_le {Ω V E K : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype E] [Fintype K]
    (tail head : E → V) (spin : Ω → V → K → ℝ) (field : E → K → ℝ)
    (invJ : ℝ≥0)
    (hDomination : HasSubgaussianMGF (fssBondObservable tail head spin field)
      (invJ * fssBondNormSq field) μ) :
    (∫ ω, fssBondObservable tail head spin field ω ^ 2 ∂μ) ≤
      (invJ : ℝ) * ∑ e, ∑ k, field e k ^ 2 := by
  sorry


/-- A positive graph Laplacian mode has second moment bounded by the
inverse eigenvalue. The Laplacian eigenmode is specified by its weak form
against all vertex test functions. The domination hypothesis applies to the
bond field given by the mode's gradient in one spin component. -/
theorem fssModeSecondMoment_le {Ω V E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype V] [Fintype E]
    (tail head : E → V) (spin : Ω → V → ℝ) (u : V → ℝ)
    (invJ : ℝ≥0) {eigenvalue : ℝ} (hEigenvalue : 0 < eigenvalue)
    (hMode : ∀ v : V → ℝ, (∑ e, (u (head e) - u (tail e)) *
      (v (head e) - v (tail e))) = eigenvalue * ∑ x, u x * v x)
    (hDomination : HasSubgaussianMGF
      (fssBondObservable tail head (fun ω x (_ : Unit) => spin ω x)
        (fun e _ => u (head e) - u (tail e)))
      (invJ * fssBondNormSq (fun e (_ : Unit) => u (head e) - u (tail e))) μ) :
    (∫ ω, (∑ x, u x * spin ω x) ^ 2 ∂μ) ≤ (invJ : ℝ) / eigenvalue * ∑ x, u x ^ 2 := by
  sorry

/-! ## Torus O(N) Gibbs measure: Gaussian domination discharged

On the periodic box `(ZMod L)^d`, `L` even, with nearest-neighbour coupling `β > 0`, bounded
measurable spins and a nonzero finite a priori measure, CP-61.4 supplies the sub-Gaussian MGF
hypothesis above with `invJ = 2/β` for every gradient bond field. Composing it with the two
conditional bounds gives them with no domination hypothesis. Bonds are oriented, so for
`L > 2` every unordered nearest-neighbour pair is counted twice. -/

section TorusGibbs

variable {d L N : ℕ}

theorem fssTorusGibbs_bondSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (h : (Fin d → ZMod L) → Fin N → ℝ) :
    (∫ ω, fssBondObservable (fun e : fssGDTorusBond d L => e.1.1) (fun e => e.1.2)
        (fun ω x k => σ (ω x) k) (fun e k => h e.1.2 k - h e.1.1 k) ω ^ 2
        ∂(fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β))) ≤
      2 / β * ∑ e : fssGDTorusBond d L, ∑ k, (h e.1.2 k - h e.1.1 k) ^ 2 := by
  sorry

theorem fssTorusGibbs_modeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) (u : (Fin d → ZMod L) → ℝ)
    {eigenvalue : ℝ} (hEigenvalue : 0 < eigenvalue)
    (hMode : ∀ v : (Fin d → ZMod L) → ℝ, (∑ e : fssGDTorusBond d L,
      (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)) = eigenvalue * ∑ x, u x * v x) :
    (∫ ω, (∑ x, u x * σ (ω x) k₀) ^ 2
        ∂(fssGDGibbsMeasure μ₀ σ (fssGDTorusCoupling β))) ≤
      2 / β / eigenvalue * ∑ x, u x ^ 2 := by
  sorry

end TorusGibbs

end Coelestis.CriticalPhenomena
