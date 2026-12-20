import Coelestis.ClassicalMechanics.MagneticDarbouxShift

set_option autoImplicit false
namespace Coelestis.ClassicalMechanics

/-- The magnetic chart has the explicit inverse momentum translation. -/
theorem magnetic_darboux_inverse_formula {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E) :
    ∃ e : (E × E) ≃ (E × E), (∀ z, e z = (z.1, z.2 + A z.1)) ∧
      (∀ z, e.symm z = (z.1, z.2 - A z.1)) := by
  let e : (E × E) ≃ (E × E) := Equiv.prodCongrRight fun q => Equiv.addRight (A q)
  refine ⟨e, ?_, ?_⟩
  · intro z
    rfl
  · intro z
    rfl

end Coelestis.ClassicalMechanics
