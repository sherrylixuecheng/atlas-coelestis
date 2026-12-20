import Mathlib.Probability.Moments.Basic

/-!
# NE-18 · Chernoff bounds for finite sums of real-valued independent samples

Mathlib's independence theorems give integrability and additivity of
the cumulant generating function under one-coordinate exponential
integrability. Apply Chernoff at the threshold n a. Positive and
negative tilt parameters give the right and left tails separately.
The law may be continuous. These finite-sample inequalities are the
one-sided upper-bound ingredients before optimizing over the tilt.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Coelestis.Nonequilibrium

theorem cramer_chernoff_product {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (Y : Ω → ℝ) (hident : ∀ i, IdentDistrib (X i) Y μ μ)
    (a t : ℝ) (hmgf : Integrable (fun ω => Real.exp (t * Y ω)) μ) :
    let S := ∑ i ∈ s, X i
    let ub := Real.exp ((s.card : ℝ) * (cgf Y μ t - t * a))
    (0 ≤ t → μ.real {ω | (s.card : ℝ) * a ≤ S ω} ≤ ub) ∧
    (t ≤ 0 → μ.real {ω | S ω ≤ (s.card : ℝ) * a} ≤ ub) := by
  let S := ∑ i ∈ s, X i
  have h_each (i : ι) : Integrable (fun ω => Real.exp (t * X i ω)) μ :=
    ((hident i).comp (measurable_const_mul t).exp).integrable_iff.2 hmgf
  have hS : Integrable (fun ω => Real.exp (t * S ω)) μ :=
    hind.integrable_exp_mul_sum hX (fun i _ => h_each i)
  have hcgf : cgf S μ t = s.card * cgf Y μ t := by
    rw [hind.cgf_sum hX (fun i _ => h_each i)]
    have hm (i : ι) := mgf_congr_of_identDistrib (X i) Y (hident i) t
    simp only [cgf, hm,
      Finset.sum_const, nsmul_eq_mul]
  have h_exp : -t * ((s.card : ℝ) * a) + cgf S μ t =
      (s.card : ℝ) * (cgf Y μ t - t * a) := by rw [hcgf]; ring
  dsimp only
  constructor
  · intro ht
    simpa only [h_exp] using measure_ge_le_exp_cgf ((s.card : ℝ) * a) ht hS
  · intro ht
    simpa only [h_exp] using measure_le_le_exp_cgf ((s.card : ℝ) * a) ht hS

theorem cramer_chernoff_product_zero_t {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (Y : Ω → ℝ) (hident : ∀ i, IdentDistrib (X i) Y μ μ)
    (a : ℝ) (hmgf : Integrable (fun ω => Real.exp (0 * Y ω)) μ) :
    μ.real {ω | (s.card : ℝ) * a ≤ ∑ i ∈ s, X i ω} ≤ 1 := by
  have h := (cramer_chernoff_product μ s X hX hind Y hident a 0 hmgf).1 le_rfl
  simpa using h

end Coelestis.Nonequilibrium
