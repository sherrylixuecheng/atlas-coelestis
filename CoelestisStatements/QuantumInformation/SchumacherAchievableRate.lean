import Mathlib
import CoelestisStatements.QuantumInformation.TypicalSpectrum
import CoelestisStatements.QuantumInformation.SchumacherSubspaceCoding
import CoelestisStatements.QuantumInformation.SchumacherStrongConverse

/-!
# QI-29 · Achievable rates above spectral entropy

Use the product eigenbasis on the support. Rates and entropy are in nats.
For every target amplitude below one, all sufficiently long blocks admit
a retained basis of the requested size. Splitting off its complement gives
the explicit trace-preserving replacement channel of SchumacherSubspaceCoding.
At any rate above the entropy the retained mass tends to one, and the
entanglement fidelity is at least the square of that mass.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- The retained dimension and mass come from the same spectral cutoff. -/
theorem schumacher_achievable_rate {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [DecidableEq ι]
    (p : PMF ι) (hp : ∀ i, 0 < (p i).toReal) (R : ℝ) (hr : iidSpectralEntropy p < R)
    (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Finset (Fin n → ι), s.Nonempty ∧
      (s.card : ℝ) ≤ Real.exp (n * R) ∧ a < ∑ x ∈ s, ∏ j, (p (x j)).toReal := by
  sorry

/-- On the retained/discarded spectral splitting the actual Kraus fidelity
exceeds the squared target, including the discarded branches. -/
theorem schumacher_achievable_fidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (s : Finset ι) (k₀ : ↥s) (a : ℝ) (ha : 0 ≤ a)
    (hm : a < ∑ x ∈ s, w x) :
    let ρ := Matrix.diagonal (Sum.elim (fun k : ↥s => (w k.val : ℂ))
      (fun j : ↥(sᶜ : Finset ι) => (w j.val : ℂ)))
    a ^ 2 < ‖Matrix.trace (ρ * ((schumacherKeep (κ := ↥s) (η := ↥(sᶜ : Finset ι)))ᴴ *
      schumacherKeep))‖ ^ 2 + ∑ j : ↥(sᶜ : Finset ι),
        ‖Matrix.trace (ρ * (schumacherKeepᴴ * schumacherDrop k₀ j))‖ ^ 2 := by
  sorry

end Coelestis.QuantumInformation
