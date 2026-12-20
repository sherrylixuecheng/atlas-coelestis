import Coelestis.QuantumFieldTheory.FiniteModeKGCausalConstruction
/-! QF-01 conditional bridge. Once a finite-mode commutator is identified with
 the causal kernel, spacelike kernel vanishing gives microcausality.
Reference: Wightman (1964), Streater--Wightman (1964), Haag (1992). -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

def IsSpacelike {X : Type*} (spacelike : X → X → Prop) (x y : X) : Prop := spacelike x y

theorem finiteKG_microcausal_of_spacelike_vanishing {X : Type*} {n : ℕ}
    (phase : Fin n → X → ℝ) (frequency w : Fin n → ℝ)
    (spacelike : X → X → Prop)
    (hvanish : ∀ x y, spacelike x y → finiteKGKernel phase frequency w x y = 0) :
    ∀ x y, IsSpacelike spacelike x y → finiteKGKernel phase frequency w x y = 0 := by
  intro x y hxy
  exact hvanish x y hxy
end Coelestis.QuantumFieldTheory
