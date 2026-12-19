import CoelestisStatements.QuantumInformation.HolevoBornTrace

/-!
# QI-09 · Holevo's inequality for arbitrary finite measurements

Express the ensemble average of relative entropy as the entropy difference
by linearity in the cross term. Use the singular-outcome theorem with the
actual outcome marginal. The logarithm at a zero cell is harmless because
its weight is zero. The bound holds separately for every finite POVM.
Logarithms are natural.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {α : Type*} [Fintype α]

/-- The Holevo quantity in relative-entropy and entropy-difference form. -/
theorem holevo_average_entropy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (ρ : α → E →L[ℂ] E) (hr : ∀ a, (ρ a).IsDensityOp) :
    let σ := ∑ a, p a • ρ a
    ∑ a, p a * quantumRelativeEntropy (ρ a) σ =
      σ.vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy := by
  sorry

/-- The outcome distribution is the Born law by holevo_outcome_trace.
Neither the states nor the effects need full support. -/
theorem holevo_information_le_entropy_difference {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hr : ∀ a, (ρ a).IsDensityOp) :
    (∑ a, p a * ∑ k, holevoOutcome M (ρ a) k *
      (Real.log (holevoOutcome M (ρ a) k) -
       Real.log (∑ j, p j * holevoOutcome M (ρ j) k))) ≤
      (∑ a, p a • ρ a).vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy := by
  sorry

end Coelestis.QuantumInformation
