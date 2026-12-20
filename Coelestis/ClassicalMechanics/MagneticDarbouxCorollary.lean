import Coelestis.ClassicalMechanics.MagneticDarbouxShift
namespace Coelestis.ClassicalMechanics
/-- With a constant potential, the magnetic chart is a smooth translation. -/
theorem magnetic_darboux_constant (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) : ∃ e : (E × E) ≃ (E × E), (∀ z, e z = (z.1, z.2 + c)) := by
  let e : (E × E) ≃ (E × E) := Equiv.prodCongrRight (fun q => Equiv.addRight c)
  exact ⟨e, by intro z; rfl⟩
end Coelestis.ClassicalMechanics
