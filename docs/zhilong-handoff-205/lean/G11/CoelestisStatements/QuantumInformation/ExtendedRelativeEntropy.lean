import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

import Mathlib.Data.EReal.Operations

/-!
# QI-19 · Joint convexity of the extended-valued relative entropy

The imported real-valued relative entropy agrees with the physical one only when `ker σ ≤ ker ρ`.
Here it is extended by `⊤` off that branch. For strictly positive weights joint convexity then
holds for all positive operators: if one component has incompatible support the right side is `⊤`,
and otherwise the imported support-restricted theorem applies.

The logarithmic values of the imported real formula at zero show that the support hypothesis there
is needed: `diagonal_support_defect` is the scalar form of the counterexample
`ρ₁ = ρ₂ = σ₁ = |0⟩⟨0|`, `σ₂ = |1⟩⟨1|`.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open ContinuousLinearMap

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]

/-- Relative entropy with value `⊤` when the support condition fails. -/
noncomputable def extendedRelativeEntropy (ρ σ : E →L[ℂ] E) : EReal :=
  if ρ.HasSupportLE σ then ((quantumRelativeEntropy ρ σ : ℝ) : EReal) else ⊤

/-- Joint convexity in `(-∞, ⊤]` with no support hypothesis. -/
theorem extendedRelativeEntropy_jointly_convex {ρ₁ ρ₂ σ₁ σ₂ : E →L[ℂ] E}
    (hρ₁ : ρ₁.IsPositive) (hρ₂ : ρ₂.IsPositive) (hσ₁ : σ₁.IsPositive) (hσ₂ : σ₂.IsPositive)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t + s = 1) :
    extendedRelativeEntropy (t • ρ₁ + s • ρ₂) (t • σ₁ + s • σ₂) ≤
      (t : EReal) * extendedRelativeEntropy ρ₁ σ₁ +
        (s : EReal) * extendedRelativeEntropy ρ₂ σ₂ := by
  sorry

/-- The total real formula on diagonal weights violates midpoint convexity without the support
condition: both components evaluate to zero and the mixture to `log 2`. -/
theorem diagonal_support_defect :
    2⁻¹ * (1 * (Real.log 1 - Real.log 1)) + 2⁻¹ * (1 * (Real.log 1 - Real.log 0)) <
      1 * (Real.log 1 - Real.log (2⁻¹ * 1 + 2⁻¹ * 0)) := by
  sorry

end Coelestis.QuantumInformation
