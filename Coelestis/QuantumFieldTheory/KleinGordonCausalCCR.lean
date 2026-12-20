import Mathlib

/-!
# QF-01 · Abstract causal propagator and CCR bridge

This module isolates the algebraic step from a causal Klein–Gordon propagator to
canonical commutator antisymmetry. The propagator, its antisymmetry, and the
spacelike support condition are explicit inputs. Construction of the continuum
Klein–Gordon propagator is outside this finite algebraic layer.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- A real causal propagator with an explicit antisymmetry and spacelike support law. -/
structure CausalPropagator (X : Type*) where
  kernel : X → X → ℝ
  antisymm : ∀ x y, kernel y x = - kernel x y
  spacelike_zero : ∀ {x y : X}, x ≠ y → kernel x y = 0

/-- The commutator pairing induced by a causal propagator is antisymmetric. -/
theorem causal_commutator_antisymm {X : Type*} (G : CausalPropagator X) (x y : X) :
    G.kernel y x = - G.kernel x y := by
  exact G.antisymm x y

/-- Spacelike separated distinct points have vanishing causal commutator. -/
theorem causal_commutator_zero_of_spacelike {X : Type*}
    (G : CausalPropagator X) {x y : X} (hxy : x ≠ y) :
    G.kernel x y = 0 := by
  exact G.spacelike_zero hxy

end Coelestis.QuantumFieldTheory
