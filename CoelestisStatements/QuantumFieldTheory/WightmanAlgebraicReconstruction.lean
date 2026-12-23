import PhyslibAlpha.ProbabilisticTheory.StarAlgebra.GNS
import Mathlib.LinearAlgebra.Isomorphisms

/- Narrow Physlib dependency: no existing CoelestisShared.Physlib wrapper exports PhyslibAlpha.ProbabilisticTheory.StarAlgebra.GNS. -/
/-!
# Algebraic vacuum reconstruction (QF-75)

A normalized, Hermitian, positive complex linear functional on a unital star algebra
determines a dense invariant domain in its GNS Hilbert space. Left multiplication acts on
that domain because Cauchy–Schwarz makes the null space a left ideal. The class of the unit
is a unit cyclic vector, and its matrix elements recover the functional.

This is the algebraic step of Wightman reconstruction. The construction of the test-function
algebra and its state from distributions, spacetime covariance, locality and the spectrum
condition require additional arguments.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open PhyslibAlpha.ProbabilisticTheory
open UniformSpace

namespace Coelestis.QuantumFieldTheory

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

/-- A positive algebraic vacuum functional is realized by a cyclic representation on
a dense invariant domain in its GNS Hilbert space, with the involution implemented by
the adjoint identity on that domain. -/
theorem wightman_algebraic_reconstruction (ω : AlgState A) :
    ∃ (D : Submodule ℂ ω.GNS) (π : A →ₐ[ℂ] Module.End ℂ D) (Ω : D),
      ‖(Ω : ω.GNS)‖ = 1 ∧
      DenseRange (fun a => ((π a Ω : D) : ω.GNS)) ∧
      Function.Surjective (fun a => π a Ω) ∧
      (∀ (a : A) (x y : D), ⟪(x : ω.GNS), ((π a y : D) : ω.GNS)⟫_ℂ =
        ⟪((π (star a) x : D) : ω.GNS), (y : ω.GNS)⟫_ℂ) ∧
      ∀ a, ⟪(Ω : ω.GNS), ((π a Ω : D) : ω.GNS)⟫_ℂ = ω a := by
  sorry

end Coelestis.QuantumFieldTheory
