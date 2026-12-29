import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeConditionedDLR
import CoelestisStatements.CriticalPhenomena.FSSVectorSpecificationAssembly
import GibbsMeasure.Specification.InvariantDecomposition

/-!
# CP-18 · An extreme FSS Gibbs law with spontaneous magnetization

The low-temperature periodic limit gives a conditioned shift-invariant
Gibbs law with nonzero magnetization. Its ergodic decomposition uses the
same vector FSS specification. At least one extreme component must have
nonzero mean spin, since the one-site spin expectation averages over the
decomposition.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure ProbabilityTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The vector FSS specification has an extreme shift-invariant probability
law whose true one-site magnetization is nonzero under the FSS infrared
low-temperature bound. -/
theorem fssIV_exists_extremeGibbs_nonzero_magnetization
    {d N : ℕ} (hd : 3 ≤ d) {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    {β : ℝ} (hβ : 0 < β) (hLarge : 4 * N * fssUniConstant d ≤ β) :
    ∃ γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1),
      (∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) (A : Set (fssIVConfig d N)),
        MeasurableSet A → (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η) ∧
      ∃ (ν : Measure (fssIVConfig d N)) (k : Fin N),
        ν ∈ (invariantG γ (shiftGroup (Fin d → ℤ)
          (Fin N → Set.Icc (-1 : ℝ) 1))).extremePoints ℝ≥0∞ ∧
        ∫ ω, (ω 0 k : ℝ) ∂ν ≠ 0 := by
  sorry

end Coelestis.CriticalPhenomena
