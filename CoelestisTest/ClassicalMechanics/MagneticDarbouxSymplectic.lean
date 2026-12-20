import Coelestis.ClassicalMechanics.MagneticDarbouxSymplectic
open scoped RealInnerProductSpace
namespace CoelestisTest.ClassicalMechanics
example (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E × E) :
    ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ =
      ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ := by rfl
end CoelestisTest.ClassicalMechanics
