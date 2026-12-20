import Mathlib

/-! Abstract causal propagator CCR bridge for QF-01. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
structure CausalPropagator (X : Type*) where
  kernel : X → X → ℝ
  antisymm : ∀ x y, kernel y x = - kernel x y
  spacelike_zero : ∀ {x y : X}, x ≠ y → kernel x y = 0
 theorem causal_commutator_antisymm {X : Type*} (G : CausalPropagator X) (x y : X) :
    G.kernel y x = - G.kernel x y := by sorry
 theorem causal_commutator_zero_of_spacelike {X : Type*} (G : CausalPropagator X)
    {x y : X} (hxy : x ≠ y) : G.kernel x y = 0 := by sorry
end Coelestis.QuantumFieldTheory
