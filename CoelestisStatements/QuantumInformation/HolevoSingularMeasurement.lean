import CoelestisStatements.QuantumInformation.HolevoMeasurement
import CoelestisStatements.QuantumInformation.HolevoOutcomeCoarseGraining
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

/-!
# QI-09 · Singular signals and grouped projective measurements

Apply the faithful bound and classical log-sum before removing the same
identity shift from both operators. AxQMLib supplies the quantum limit.
A zero reference block also has zero signal mass by support inclusion,
so its regularized contribution vanishes identically.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
  [Fintype κ] [Fintype ι] [Nonempty ι]

noncomputable def holevoBlock (b : OrthonormalBasis (κ × ι) ℂ E)
    (T : E →L[ℂ] E) (k : κ) : ℝ := ∑ j : ι, holevoBorn b T (k,j)

/-- Grouped outcomes preserve the finite branch of relative entropy. -/
theorem holevo_block_support (b : OrthonormalBasis (κ × ι) ℂ E) (A B : E →L[ℂ] E)
    (hB : B.IsPositive) (h : A.HasSupportLE B) (k : κ)
    (hz : holevoBlock b B k = 0) : holevoBlock b A k = 0 := by
  sorry

/-- Data processing for a grouped basis measurement without faithfulness. -/
theorem holevo_singular_blocks (b : OrthonormalBasis (κ × ι) ℂ E) (A B : E →L[ℂ] E)
    (hA : A.IsPositive) (hB : B.IsPositive) (h : A.HasSupportLE B) :
    (∑ k, holevoBlock b A k * (Real.log (holevoBlock b A k) - Real.log (holevoBlock b B k))) ≤
      quantumRelativeEntropy A B := by
  sorry

end Coelestis.QuantumInformation
