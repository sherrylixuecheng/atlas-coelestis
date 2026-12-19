import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-!
# Finite-block spectral bounds for Schumacher compression (QI-29)

For a nonnegative finite spectrum of total mass one, the number of eigenvectors
with eigenvalues at least L > 0 is at most 1/L. On any retained set, the total
mass is bounded by the mass above U plus the retained dimension times U.
For an i.i.d. block spectrum, these estimates apply to the usual exponential
thresholds around the entropy. The probabilistic typicality limit and coding
and decoding channels are separate steps.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumInformation

/-- A lower spectral cutoff bounds the dimension of the retained eigenvector span. -/
theorem typical_spectrum_card_le {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (hWeight : ∀ i, 0 ≤ weight i) (hTotal : ∑ i, weight i = 1)
    (retained : Finset ι) {lower : ℝ} (hLower : 0 < lower)
    (hRetained : ∀ i ∈ retained, lower ≤ weight i) :
    (retained.card : ℝ) ≤ 1 / lower := by
  sorry

/-- Any retained eigenvector set has small mass if its dimension and the high-weight tail are small. -/
theorem retained_spectrum_mass_le {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (retained : Finset ι) {upper : ℝ} (hUpper : 0 ≤ upper) :
    ∑ i ∈ retained, weight i ≤
      (∑ i ∈ Finset.univ.filter (fun i => upper < weight i), weight i) +
        (retained.card : ℝ) * upper := by
  sorry

end Coelestis.QuantumInformation
