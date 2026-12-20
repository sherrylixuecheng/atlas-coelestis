import Coelestis.QuantumFieldTheory.ScatteringSpeciesMomentum
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-- Human reference: the linear charge constraint is the kinematic
opposite-momentum step used in relativistic scattering analyses; see
Weinberg, *The Quantum Theory of Fields*, Vol. I,
https://doi.org/10.1017/CBO9781139644167. -/
theorem scattering_species_parent_assembly {V W ι : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis ι ℝ V) (A B : V →ₗ[ℝ] W) (q : W)
    (hpos : ∀ i, A (b i) + B (-b i) = q)
    (hneg : ∀ i, A (-b i) + B (b i) = q) : A = B :=
  scattering_mixed_linear_charge b A B q hpos hneg
end Coelestis.QuantumFieldTheory
