import CoelestisStatements.QuantumFieldTheory.ScatteringSpeciesMomentum
import Mathlib
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
theorem scattering_species_parent_assembly {V W ι : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ V) (A B : V →ₗ[ℝ] W) (q : W)
    (hpos : ∀ i, A (b i) + B (-b i) = q)
    (hneg : ∀ i, A (-b i) + B (b i) = q) : A = B := by
  exact scattering_mixed_linear_charge b A B q hpos hneg
end Coelestis.QuantumFieldTheory
