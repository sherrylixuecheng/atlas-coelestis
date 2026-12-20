import Coelestis.QuantumFieldTheory.ScalarMicrocausalityBridge
namespace Coelestis.QuantumFieldTheory
example {X : Type*} {n : ℕ} (phase : Fin n → X → ℝ) (frequency w : Fin n → ℝ)
    (spacelike : X → X → Prop)
    (h : ∀ x y, spacelike x y → finiteKGKernel phase frequency w x y = 0) :
    ∀ x y, IsSpacelike spacelike x y → finiteKGKernel phase frequency w x y = 0 :=
  finiteKG_microcausal_of_spacelike_vanishing phase frequency w spacelike h
end Coelestis.QuantumFieldTheory
