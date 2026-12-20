import Coelestis.Nonequilibrium.CramerChernoffProduct
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Coelestis.Nonequilibrium
/-- Human reference: Cramér's exponential bound and Chernoff's product form,
see Cramér, *Random Variables and Probability Distributions*,
https://doi.org/10.1007/978-3-642-64924-4. -/
theorem cramer_parent_chernoff_product {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Finset ι)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (Y : Ω → ℝ) (hident : ∀ i, IdentDistrib (X i) Y μ μ)
    (a t : ℝ) (hmgf : Integrable (fun ω => Real.exp (t * Y ω)) μ) :
    let S := ∑ i ∈ s, X i
    let ub := Real.exp ((s.card : ℝ) * (cgf Y μ t - t * a))
    (0 ≤ t → μ.real {ω | (s.card : ℝ) * a ≤ S ω} ≤ ub) ∧
    (t ≤ 0 → μ.real {ω | S ω ≤ (s.card : ℝ) * a} ≤ ub) :=
  cramer_chernoff_product μ s X hX hind Y hident a t hmgf
end Coelestis.Nonequilibrium
