import CoelestisStatements.CondensedMatter.TKNNKuboChern
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# CD-12 · Interband Kubo integrand and the occupied projector trace

At a single momentum, express the Hamiltonian and the occupied projector in a
common orthonormal energy basis. The Hamiltonian is diagonal with real energies;
the projector is diagonal with entries one on occupied states and zero elsewhere.
The two supplied projector tangents satisfy the linearizations of `P² = P` and
`HP = PH` in this basis, with the given Hamiltonian derivative matrix elements.

Linearized idempotence kills the same-occupation blocks of each tangent.
Linearized commutation determines the cross-occupation blocks by dividing the
Hamiltonian matrix elements by the corresponding occupied-minus-empty energy
difference. Thus only the occupied–empty gap is needed, and internal degeneracies
are allowed. Taking the trace gives the Kubo convention `i Tr(P[D₀,D₁])`, whose
real part is minus the imaginary part of the trace. The construction of a
differentiable spectral projector and the global Chern integral are separate.
-/

set_option autoImplicit false

open BerryGeometry
open scoped Matrix

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Occupied projector in the energy basis at the point of evaluation. -/
def tknnOccupationProjector (occ : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if i ∈ occ then 1 else 0

/-- Interband Hall integrand for two Hamiltonian tangents in the energy basis,
with the same orientation as `kuboHallIntegrand`. -/
noncomputable def tknnInterbandHallIntegrand (energy : ι → ℝ) (occ : Finset ι)
    (F : Fin 2 → Matrix ι ι ℂ) : ℂ :=
  Complex.I * ∑ n ∈ occ, ∑ m ∈ occᶜ,
    (F 0 n m * F 1 m n - F 1 n m * F 0 m n) / (((energy n - energy m : ℝ) : ℂ) ^ 2)

/-- The linearized occupied-projector constraints identify the interband Hall
integrand with `i Tr(P[D₀,D₁])`, allowing degeneracies within either block. -/
theorem tknnInterbandHallIntegrand_eq_occupationProjectorTrace
    (energy : ι → ℝ) (occ : Finset ι) (F D : Fin 2 → Matrix ι ι ℂ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, energy n ≠ energy m)
    (hIdem : ∀ μ, tknnOccupationProjector occ * D μ + D μ * tknnOccupationProjector occ = D μ)
    (hComm : ∀ μ,
      let E := Matrix.diagonal fun i => (energy i : ℂ)
      E * D μ - D μ * E = tknnOccupationProjector occ * F μ - F μ * tknnOccupationProjector occ) :
    tknnInterbandHallIntegrand energy occ F = Complex.I * Matrix.trace
      (tknnOccupationProjector occ * (D 0 * D 1 - D 1 * D 0)) := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Specialization of the matrix-level projector identity to the existing
pointwise `kuboHallIntegrand` definition. -/
theorem kuboHallIntegrand_eq_occupationProjectorTrace
    (data : PointwiseEigenbasisData (Fin 2) ι H) (occ : Finset ι)
    (D : Fin 2 → Matrix ι ι ℂ)
    (hGap : ∀ n ∈ occ, ∀ m ∉ occ, data.energy n ≠ data.energy m)
    (hIdem : ∀ μ, tknnOccupationProjector occ * D μ + D μ * tknnOccupationProjector occ = D μ)
    (hComm : ∀ μ,
      let F := Matrix.of (data.hamiltonianDerivativeMatrixElement μ)
      let E := Matrix.diagonal fun i => (data.energy i : ℂ)
      E * D μ - D μ * E = tknnOccupationProjector occ * F - F * tknnOccupationProjector occ) :
    kuboHallIntegrand data occ = Complex.I * Matrix.trace
      (tknnOccupationProjector occ * (D 0 * D 1 - D 1 * D 0)) := by
  sorry

end Coelestis.CondensedMatter
