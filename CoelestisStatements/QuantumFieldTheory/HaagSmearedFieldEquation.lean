import Mathlib

/-!
# QF-08 · Transfer of the field equation on a common invariant domain

Two fields with equal diagonal vacuum two-point forms have equal norms of
their vacuum excitations. If one solves the smeared field equation, the
residual of the other annihilates the vacuum. Locality gives its vanishing
on the dense spacelike vacuum orbit, and closability extends this to its
entire common domain. The test-function operator can be the Klein–Gordon
operator and the orbit can come from a spacelike local algebra.
Equality of the two-point forms, existence of the domain and spacelike
cyclicity are hypotheses. Equality of all higher vacuum correlators
requires an additional free-field argument.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- The field equation transfers from the reference vacuum two-point form
to a second field with a common invariant domain and a dense commuting
vacuum orbit for the smeared residuals. -/
theorem haag_field_equation_of_two_point {H G F A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (D : Submodule ℂ H) (Ω : D) (Ωref : G)
    (P : F → F) (φ : F → D →ₗ[ℂ] H) (φref : F → G →ₗ[ℂ] G)
    (orbit : A → D →ₗ[ℂ] D) (action : A → H →ₗ[ℂ] H)
    (hDense : DenseRange (fun a => ((orbit a Ω : D) : H)))
    (hTwo : ∀ f, ⟪φ f Ω, φ f Ω⟫_ℂ = ⟪φref f Ωref, φref f Ωref⟫_ℂ)
    (hFree : ∀ f, φref (P f) Ωref = 0)
    (hLocal : ∀ a f x, φ (P f) (orbit a x) = action a (φ (P f) x))
    (hClosable : ∀ f, (⟨D, φ (P f)⟩ : H →ₗ.[ℂ] H).IsClosable) :
    ∀ f x, φ (P f) x = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
