import Mathlib

/-!
# QF-21 · Common momentum coefficient for mixed elastic channels

For two species, a vector charge linear in individual momentum has
center-of-momentum sum given by the difference of their coefficient maps.
Conservation at opposite nonzero outgoing momenta along spanning test
directions forces those maps to agree. This is a kinematic constraint for
the linear sector; connection to nonzero analytic channels, spin mixing
and classification of the full symmetry algebra remain separate.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Opposite outgoing directions spanning the momentum space fix a common coefficient. -/
theorem scattering_mixed_linear_charge {V W ι : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ V) (A B : V →ₗ[ℝ] W) (q : W)
    (hpos : ∀ i, A (b i) + B (-b i) = q)
    (hneg : ∀ i, A (-b i) + B (b i) = q) :
    A = B := by
  sorry

end Coelestis.QuantumFieldTheory
