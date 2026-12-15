import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# QM-20 · Unsöld closure bound

Use a finite orthonormal eigenbasis of the unperturbed Hamiltonian with real energies
`e` and ground index `g`. The Hermitian perturbation is `V`. A positive lower bound
`Δ` on every excitation energy ensures that the ground level is nondegenerate.

Closure identifies the sum of squared transition amplitudes out of the ground state with
the ground-state variance of `V`. Bounding each inverse excitation energy by `1 / Δ`
then bounds the magnitude of the second-order Rayleigh–Schrödinger coefficient.
This statement uses the formal coefficient from QM-06. The average-excitation-energy
approximation, eigenvalue-branch convergence and infinite-dimensional systems are outside its scope.
-/

namespace Coelestis.QuantumFoundations

open FQChem.StatePrep.PerturbationTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **QM-20.1.** The ground-state quadratic energy shift is nonpositive and its magnitude
is at most the ground-state variance of the perturbation divided by the gap lower bound. -/
theorem unsold_second_order_bound (e : ι → ℝ) (V : Matrix ι ι ℂ) (g : ι) (Δ : ℝ)
    (hHerm : V.IsHermitian) (hΔ : 0 < Δ) (hGap : ∀ i, i ≠ g → Δ ≤ e i - e g) :
    quadraticShift e V g ≤ 0 ∧
      |quadraticShift e V g| ≤ (((V * V) g g).re - (V g g).re ^ 2) / Δ := by
  sorry

end Coelestis.QuantumFoundations
