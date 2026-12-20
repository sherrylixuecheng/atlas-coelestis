import CoelestisStatements.ClassicalMechanics.MagneticDarbouxShift

set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Coelestis.ClassicalMechanics

/-! A genuine symplectic subcase of the magnetic Darboux pullback.
If the derivative of the momentum shift is self-adjoint, its antisymmetric
contribution vanishes and the canonical pairing is preserved exactly.
-/

theorem magnetic_darboux_pullback_of_selfAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E → E) (z u v : E × E) (ha : DifferentiableAt ℝ A z.1)
    (hself : ∀ a b : E, ⟪a, fderiv ℝ A z.1 b⟫_ℝ = ⟪b, fderiv ℝ A z.1 a⟫_ℝ) :
    let D := fderiv ℝ (fun x : E × E => (x.1, x.2 + A x.1)) z
    ⟪(D u).1, (D v).2⟫_ℝ - ⟪(D v).1, (D u).2⟫_ℝ =
      ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ := by
  rw [magnetic_darboux_pullback A z u v ha]
  rw [hself u.1 v.1]
  ring

end Coelestis.ClassicalMechanics
