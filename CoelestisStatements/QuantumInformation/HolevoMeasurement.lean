import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.UnitaryTwirl
import Mathlib.Tactic

/-!
# QI-09 · Holevo bound for orthonormal-basis measurements

Finite faithful density operators need not commute. A uniform sign twirl in
the measurement basis erases off-diagonal entries. Apply AxQMLib's mixed-unitary
relative-entropy inequality, then evaluate both logarithms on that basis.
The output uses natural logarithms and the Born probabilities of the ensemble
mean. Arbitrary POVMs and singular signal states are outside this result.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module
open scoped InnerProductSpace
namespace Coelestis.QuantumInformation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
  [Fintype ι]

noncomputable def holevoBorn (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) (i : ι) : ℝ :=
  (⟪b i, A (b i)⟫_ℂ).re

/-- Classical relative entropy of the basis distributions is bounded by
quantum relative entropy, without a shared eigenbasis assumption. -/
theorem holevo_basis_dpi (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E)
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    (∑ i, holevoBorn b A i * (Real.log (holevoBorn b A i) - Real.log (holevoBorn b B i))) ≤
      quantumRelativeEntropy A B := by
  sorry

/-- The label-to-outcome mutual information is at most the Holevo quantity
in its average relative-entropy form for a faithful ensemble. -/
theorem holevo_basis_measurement {α : Type*} [Fintype α] (b : OrthonormalBasis ι ℂ E)
    (p : α → ℝ) (ρ : α → E →L[ℂ] E) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hρ : ∀ a, IsStrictlyPositive (ρ a))
    (htr : ∀ a, LinearMap.trace ℂ E (ρ a).toLinearMap = 1) :
    let mean := ∑ a, p a • ρ a
    (∀ a, ∑ i, holevoBorn b (ρ a) i = 1) ∧
    (∑ a, p a * ∑ i, holevoBorn b (ρ a) i *
      (Real.log (holevoBorn b (ρ a) i) - Real.log (holevoBorn b mean i))) ≤
      ∑ a, p a * quantumRelativeEntropy (ρ a) mean := by
  sorry

end Coelestis.QuantumInformation
