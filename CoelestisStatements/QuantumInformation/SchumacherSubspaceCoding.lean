import Mathlib

/-!
# QI-29 · Subspace compression with a replacement symbol

Decompose the source basis into retained and discarded indices.
The encoder preserves the entire retained block coherently and replaces
each discarded basis state by one fixed retained symbol, using a Kraus
operator per discarded index. The decoder includes the retained block
back into the source. We verify trace-preserving Kraus completeness
and lower bound the entanglement-fidelity Kraus expression by the
square of the source weight retained. The asymptotic rate and converse
for arbitrary channels are separate.
-/

set_option autoImplicit false
namespace Coelestis.QuantumInformation

open Matrix
open scoped BigOperators

variable {κ η : Type*} [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η]

/-- The success Kraus operator keeps all retained basis coordinates coherently. -/
def schumacherKeep : Matrix κ (κ ⊕ η) ℂ :=
  fun k i => if i = Sum.inl k then 1 else 0

/-- A discarded basis state is replaced by the designated retained symbol. -/
def schumacherDrop (k₀ : κ) (j : η) : Matrix κ (κ ⊕ η) ℂ :=
  fun k i => if k = k₀ ∧ i = Sum.inr j then 1 else 0

/-- Retained spectral block, represented as an orthogonal projection. -/
def schumacherProjection : Matrix (κ ⊕ η) (κ ⊕ η) ℂ :=
  Matrix.diagonal fun i => Sum.elim (fun _ : κ => 1) (fun _ : η => 0) i

/-- The retained block operation is the expected projection after decoding. -/
theorem schumacher_keep_projection :
    (schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep = schumacherProjection := by
  sorry

/-- The embedding decoder and the compression encoder satisfy Kraus completeness. -/
theorem schumacher_kraus_complete (k₀ : κ) :
    (schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep +
      (∑ j : η, (schumacherDrop k₀ j)ᴴ * schumacherDrop k₀ j) = 1 ∧
      schumacherKeep (κ := κ) (η := η) * (schumacherKeep (κ := κ) (η := η))ᴴ = 1 := by
  sorry

/-- Contribution of the success branch gives the compression fidelity bound. -/
theorem schumacher_entanglement_fidelity_lower (k₀ : κ) (ρ : Matrix (κ ⊕ η) (κ ⊕ η) ℂ) :
    ‖∑ k : κ, ρ (Sum.inl k) (Sum.inl k)‖ ^ 2 ≤
      ‖Matrix.trace (ρ * ((schumacherKeep (κ := κ) (η := η))ᴴ * schumacherKeep))‖ ^ 2 +
        ∑ j : η, ‖Matrix.trace
          (ρ * ((schumacherKeep (κ := κ) (η := η))ᴴ * schumacherDrop k₀ j))‖ ^ 2 := by
  sorry

end Coelestis.QuantumInformation
