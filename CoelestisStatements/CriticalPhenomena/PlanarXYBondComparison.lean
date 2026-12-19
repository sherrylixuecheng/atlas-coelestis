import CoelestisStatements.CriticalPhenomena.PlanarXYGinibre

/-!
# CP-22 · Monotonicity under finite ferromagnetic bond additions

Put the weak system on u+v and the strong system on u−v. After the
Haar change of variables the replicated interaction splits into cosine
and sine kernels with coefficients J+K and K−J. Both are nonnegative.
The probe difference is twice a rank-one sine kernel. This gives the
comparison directly, without interchanging differentiation and integration.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.CriticalPhenomena.Ginibre

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]

/-- Comparison of normalized expectations. The probe need not occur in the energy. -/
theorem xy_bond_comparison (half : ∀ x : G, ∃ u, u + u = x) {ι : Type*} [Fintype ι]
    (c s : ι → G → ℝ) (hc : ∀ i, Continuous (c i)) (hs : ∀ i, Continuous (s i))
    (hplus : ∀ i u v, c i (u+v) = c i u * c i v - s i u * s i v)
    (hminus : ∀ i u v, c i (u-v) = c i u * c i v + s i u * s i v)
    (a b : G → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ u v, a (u-v) - a (u+v) = 2 * (b u * b v))
    (J K : ι → ℝ) (hJ : ∀ i, 0 ≤ J i) (hK : ∀ i, J i ≤ K i) :
    let W := fun (L : ι → ℝ) (x : G) => Real.exp (∑ i, L i * c i x)
    (∫ x, a x * W J x ∂μ) / (∫ x, W J x ∂μ) ≤
      (∫ x, a x * W K x ∂μ) / (∫ x, W K x ∂μ) := by
  sorry

end Coelestis.CriticalPhenomena.Ginibre
