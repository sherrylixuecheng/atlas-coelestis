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

private theorem gaussianDomination_secondMoment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) : (∫ ω, X ω ^ 2 ∂μ) ≤ (c : ℝ) := by
  let q : ℝ → ℝ := fun t => (c : ℝ) * t ^ 2 / 2
  let f : ℝ → ℝ := fun t => cgf X μ t - q t
  have hInterior (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by
    simp [h.integrableExpSet_eq_univ]
  have hCgf (t : ℝ) : DifferentiableAt ℝ (cgf X μ) t :=
    (analyticAt_cgf (hInterior t)).differentiableAt
  have hq (t : ℝ) : HasDerivAt q ((c : ℝ) * t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (c : ℝ)).div_const 2 using 1
    · funext x
      simp [q]
    · simp; ring
  have hdf : deriv f = fun t => deriv (cgf X μ) t - (c : ℝ) * t := by
    funext t
    exact ((hCgf t).hasDerivAt.sub (hq t)).deriv
  have hf0 : f 0 = 0 := by simp [f, q]
  have hmax : IsLocalMax f 0 :=
    Filter.Eventually.of_forall fun t => by simpa [f, hf0, q, sub_nonpos] using h.cgf_le t
  have hdf0 : deriv f 0 = 0 := hmax.deriv_eq_zero
  have hCenter : deriv (cgf X μ) 0 = 0 := by simpa [hdf] using hdf0
  have hSecond : deriv (deriv (cgf X μ)) 0 = ∫ ω, X ω ^ 2 ∂μ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one, hCenter] using
      (iteratedDeriv_two_cgf (hInterior 0))
  have hDerivCgf : DifferentiableAt ℝ (deriv (cgf X μ)) 0 := by
    exact ((analyticAt_cgf (hInterior 0)).deriv).differentiableAt
  have hfSecond : deriv (deriv f) 0 = (∫ ω, X ω ^ 2 ∂μ) - c := by
    rw [hdf]
    simpa [hSecond] using
      (hDerivCgf.hasDerivAt.fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ))).deriv
  by_contra! hlt
  have hmin : IsLocalMin f 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hfSecond]; exact sub_pos.mpr hlt) hdf0
      ((hCgf 0).continuousAt.sub (hq 0).continuousAt)
  have heq : f =ᶠ[𝓝 (0 : ℝ)] fun _ => f 0 := by
    filter_upwards [hmax, hmin] with t ht₁ ht₂ using le_antisymm ht₁ ht₂
  have hz : deriv (deriv f) 0 = 0 := by simpa using heq.deriv.deriv_eq
  linarith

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
  exact gaussianDomination_secondMoment_le hDomination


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
  have hBound := fssBondSecondMoment_le tail head
    (fun ω x (_ : Unit) => spin ω x) (fun e _ => u (head e) - u (tail e)) invJ hDomination
  have hObservable (ω : Ω) :
      fssBondObservable tail head (fun ω x (_ : Unit) => spin ω x)
        (fun e _ => u (head e) - u (tail e)) ω = eigenvalue * ∑ x, u x * spin ω x := by
    simpa [fssBondObservable] using hMode (spin ω)
  have hEnergy : (∑ e, (u (head e) - u (tail e)) ^ 2) = eigenvalue * ∑ x, u x ^ 2 := by
    simpa only [pow_two] using hMode u
  simp only [hObservable, mul_pow, integral_const_mul] at hBound
  simp at hBound
  rw [hEnergy] at hBound
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hEigenvalue)).mp
  calc
    eigenvalue ^ 2 * (∫ ω, (∑ x, u x * spin ω x) ^ 2 ∂μ)
        ≤ (invJ : ℝ) * (eigenvalue * ∑ x, u x ^ 2) := hBound
    _ = eigenvalue ^ 2 * ((invJ : ℝ) / eigenvalue * ∑ x, u x ^ 2) := by
      field_simp

end Coelestis.CriticalPhenomena
