import CoelestisShared.Physlib.Relativity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-!
# Four-component Dirac spin blocks in a longitudinal electric field (QF-130)

Use the chiral gamma representation and natural units. At fixed transverse
momenta, the Fourier-mode Hamiltonian is γ⁰(m + pₓγ¹ + pᵧγ² + pγ³), where
only the longitudinal kinetic momentum p varies in the spatially homogeneous
longitudinal field. The positive axial basis vectors and their images under
the normalized mass-and-transverse part give two orthonormal invariant
channels with the same two-level Hamiltonian. The zero transverse-mass
case is already diagonal after a coordinate permutation. One change of
basis works at every longitudinal momentum, so it is constant during the
time evolution. Away from the zero-energy degeneracy each instantaneous
energy root has multiplicity two. No assumption about the occupation or a
many-body vacuum-persistence factor is needed for this spin decomposition.

Catalogue parent: QF-130. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Complex Polynomial Fermion Fermion.Dirac

namespace Coelestis.QuantumFieldTheory

/-- Spatial Fourier-mode Dirac Hamiltonian in the concrete chiral basis. -/
noncomputable def schwingerDiracFourHamiltonian (m px py p : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis
    (gamma (Sum.inl 0) * ((m : ℂ) • (1 : Module.End ℂ Dirac) +
      (px : ℂ) • gamma (Sum.inr 0) + (py : ℂ) • gamma (Sum.inr 1) +
      (p : ℂ) • gamma (Sum.inr 2)))

/-- The single-channel two-level Hamiltonian used in Dirac scattering. -/
def schwingerDiracTwoHamiltonian (p M : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(p : ℂ), (M : ℂ); (M : ℂ), -(p : ℂ)]

/-- Two identical channels in consecutive pairs of coordinates. -/
def schwingerDiracSpinDirectSum (p M : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(p : ℂ), (M : ℂ), 0, 0; (M : ℂ), -(p : ℂ), 0, 0;
    0, 0, (p : ℂ), (M : ℂ); 0, 0, (M : ℂ), -(p : ℂ)]

/-- One time-independent unitary identifies both spin channels with the
same two-level Hamiltonian for all longitudinal momenta. -/
theorem schwinger_dirac_two_equivalent_spin_blocks (m px py : ℝ) :
    ∃ U : Matrix (Fin 4) (Fin 4) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ p : ℝ,
        Uᴴ * schwingerDiracFourHamiltonian m px py p * U =
          schwingerDiracSpinDirectSum p (Real.sqrt (m ^ 2 + px ^ 2 + py ^ 2)) := by
  sorry

/-- Each distinct instantaneous energy root of the four-component
Hamiltonian has algebraic multiplicity exactly two. -/
theorem schwinger_dirac_energy_multiplicity_two (m px py p : ℝ)
    (hEnergy : 0 < p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2)) :
    let E := Real.sqrt (p ^ 2 + (m ^ 2 + px ^ 2 + py ^ 2))
    let χ := (schwingerDiracFourHamiltonian m px py p).charpoly
    rootMultiplicity (E : ℂ) χ = 2 ∧ rootMultiplicity (-(E : ℂ)) χ = 2 := by
  sorry

end Coelestis.QuantumFieldTheory
