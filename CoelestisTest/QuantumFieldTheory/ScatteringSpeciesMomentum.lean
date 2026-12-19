import Coelestis.QuantumFieldTheory.ScatteringSpeciesMomentum

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example (A B : ℝ →ₗ[ℝ] ℝ) (q : ℝ)
    (h₁ : A 1 + B (-1) = q) (h₂ : A (-1) + B 1 = q) : A = B := by
  apply scattering_mixed_linear_charge (Module.Basis.singleton Unit ℝ) A B q
  · intro i
    simpa using h₁
  · intro i
    simpa using h₂

end Coelestis.QuantumFieldTheory
