import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Probability.Moments.SubGaussian

/-!
# CP-39 · Finite-volume infrared bounds given Gaussian domination

The Fröhlich–Simon–Spencer second-moment estimate follows by comparing the
cumulant-generating function of a bond observable with its quadratic Gaussian
majorant. The supplied data are a probability measure on configurations, an
oriented finite edge family, real spin components, a bond field, and a
sub-Gaussian MGF bound with parameter equal to the squared bond norm times the
inverse interaction strength. For a positive Laplacian eigenmode in weak form,
testing with the spins and with the mode itself gives an inverse-eigenvalue bound.

The Gaussian domination estimate, a lattice Laplacian spectrum, and the
thermodynamic-limit argument are outside this finite-volume version.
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

end Coelestis.CriticalPhenomena
