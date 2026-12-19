import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# I.i.d. spectral typicality (QI-29)

On a finite strictly positive spectrum, self-information is minus the logarithm
of a spectral weight. Independent samples have additive self-information and
additive variance. Chebyshev bounds the probability outside a window of width
proportional to block length. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Coelestis.QuantumInformation

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

noncomputable def iidSpectralInfo (p : PMF ι) (i : ι) : ℝ :=
  -Real.log (p i).toReal

noncomputable def iidSpectralEntropy (p : PMF ι) : ℝ :=
  ∑ i, (p i).toReal * iidSpectralInfo p i

private lemma finite_memLp {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ := by
  let g : SimpleFunc α ℝ := SimpleFunc.mk f
    (fun s => (Set.toFinite (f ⁻¹' {s})).measurableSet) (Set.toFinite _)
  exact g.memLp_of_isFiniteMeasure 2 μ

/-- On a product spectrum, the atypical weight is bounded by the one-symbol
variance divided by block length times squared window width. -/
theorem iid_spectral_atypical_mass_le (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal)
    (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin n => p.toMeasure))
      {x | (n : ℝ) * ε ≤
        |-Real.log (∏ j, (p (x j)).toReal) - (n : ℝ) * iidSpectralEntropy p|} ≤
      ENNReal.ofReal (variance (iidSpectralInfo p) p.toMeasure / ((n : ℝ) * ε ^ 2)) := by
  classical
  let μ : Measure (Fin n → ι) := Measure.pi (fun _ : Fin n => p.toMeasure)
  let X := iidSpectralInfo p
  let B : (Fin n → ι) → ℝ := fun x => ∑ j, X (x j)
  have hm : ∫ i, X i ∂p.toMeasure = iidSpectralEntropy p := by
    rw [PMF.integral_eq_sum]
    simp [iidSpectralEntropy, X, smul_eq_mul]
  have hmean : ∫ x, B x ∂μ = (n : ℝ) * iidSpectralEntropy p := by
    change (∫ x, ∑ j : Fin n, X (x j) ∂μ) = _
    rw [integral_finsetSum _ (fun j _ => (finite_memLp (μ := μ)
      (fun x => X (x j))).integrable (by norm_num))]
    have he (j : Fin n) : ∫ x, X (x j) ∂μ = ∫ i, X i ∂p.toMeasure := by
      have hmj := measurePreserving_eval (fun _ : Fin n => p.toMeasure) j
      change (∫ x, X (x j) ∂μ) = _
      rw [← hmj.map_eq]
      exact (integral_map hmj.measurable.aemeasurable
        (finite_memLp X).aestronglyMeasurable).symm
    simp [he, hm, nsmul_eq_mul]
  have hvar : variance B μ = n * variance X p.toMeasure := by
    have h := variance_sum_pi (μ := fun _ : Fin n => p.toMeasure)
      (X := fun _ => X) (fun _ => finite_memLp (μ := p.toMeasure) X)
    have hB : B = ∑ j : Fin n, fun x => X (x j) := by ext x; simp [B, Finset.sum_apply]
    simpa [μ, hB, nsmul_eq_mul] using h
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := meas_ge_le_variance_div_sq (finite_memLp (μ := μ) B) (mul_pos hnr hε)
  rw [hmean, hvar] at hc
  have heq : (n : ℝ) * variance X p.toMeasure / ((n : ℝ) * ε) ^ 2 =
      variance X p.toMeasure / ((n : ℝ) * ε ^ 2) := by
    field_simp
  rw [heq] at hc
  convert hc using 2
  ext x
  simp only [Set.mem_ofPred_eq, B, X, iidSpectralInfo]
  rw [Real.log_prod (fun j _ => (hp (x j)).ne'), Finset.sum_neg_distrib]

end Coelestis.QuantumInformation
