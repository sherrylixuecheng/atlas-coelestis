import Mathlib

/-!
# QI-29 · Dimension converse for arbitrary finite quantum codes

In an eigenbasis of the source state, let E and D be arbitrary
trace-preserving Kraus families. For the classical success probabilities
of their composite each lies in [0,1] and their sum cannot exceed the
intermediate Hilbert dimension. Weighted Cauchy–Schwarz transfers this
budget to entanglement fidelity. Neither register has to be a subspace
of the other. The finite statement is independent of typicality.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix
open scoped Matrix
namespace Coelestis.QuantumInformation

/-- Each input column of a trace-preserving Kraus family has total weight one. -/
theorem schumacher_column_mass {I J A : Type*} [Fintype I] [Fintype J]
    [Fintype A] [DecidableEq I] (K : A → Matrix J I ℂ)
    (hk : ∑ a, (K a)ᴴ * K a = 1) (i : I) :
    ∑ a, ∑ j, ‖K a j i‖ ^ 2 = 1 := by
  sorry

/-- Success on orthogonal inputs sums to at most the dimension of the
transmitted system, even for noisy encoders and decoders. -/
theorem schumacher_kraus_budget {I J A B : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]
    (E : A → Matrix J I ℂ) (D : B → Matrix I J ℂ)
    (he : ∑ a, (E a)ᴴ * E a = 1) (hd : ∑ b, (D b)ᴴ * D b = 1) :
    let q := fun i => ∑ a, ∑ b, ‖(D b * E a) i i‖ ^ 2
    (∀ i, q i ≤ 1) ∧ ∑ i, q i ≤ (Fintype.card J : ℝ) := by
  sorry

/-- Entanglement fidelity for a diagonal source is bounded by its
large-eigenvalue tail plus a dimension penalty, without restricting the code
to a spectral projector. -/
theorem schumacher_arbitrary_code_converse {I J A B : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]
    (E : A → Matrix J I ℂ) (D : B → Matrix I J ℂ)
    (he : ∑ a, (E a)ᴴ * E a = 1) (hd : ∑ b, (D b)ᴴ * D b = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (u : ℝ) (hu : 0 ≤ u) :
    (∑ a, ∑ b, ‖∑ i, (p i : ℂ) * (D b * E a) i i‖ ^ 2) ≤
      (∑ i, if u < p i then p i else 0) + u * Fintype.card J := by
  sorry

end Coelestis.QuantumInformation
