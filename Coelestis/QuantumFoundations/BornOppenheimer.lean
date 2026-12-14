import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# QM-09 · Single-surface Born–Oppenheimer approximation on a finite nuclear grid

At a nuclear grid point `x`, assume a clamped-electron eigenvector `χ x` with real eigenvalue
`surface x`. If internuclear repulsion is included in the clamped Hamiltonian `H x`, the
eigenvalue includes that energy. The physical application takes a normalized eigenbranch in a
fixed electronic Hilbert space (for the ground surface, a ground eigenbranch). The identities
below use just the eigenpair relation and a complex normed electronic space, so apply in
particular to a finite electronic basis with its Hilbert norm.

The product ansatz is `Ψ x = φ x • χ x`. Let `K` be a nuclear kinetic stencil and `ε` its real
prefactor, for example `ℏ²/(2M)` when `K` approximates the negative Laplacian for one coordinate.
In the single-surface Born–Oppenheimer approximation, the stencil acts on `φ` alone, while
`surface` acts as its potential. Adding and subtracting `χ x` at every stencil entry singles out
this scalar Hamiltonian and leaves an explicit correction involving `χ y - χ x`. A scalar
eigenstate then has a pointwise full molecular residual bounded by the triangle inequality.

The bound is for a fixed grid and a chosen phase convention for the electronic eigenvectors.
It does not construct an eigenbranch, prove continuum convergence, or estimate distances to
molecular eigenvectors or dynamical transitions. No spectral gap or differentiability is used.
-/

namespace Coelestis.QuantumFoundations

open scoped BigOperators Matrix

variable {Grid Electronic : Type*} [Fintype Grid]
  [NormedAddCommGroup Electronic] [NormedSpace ℂ Electronic]

/-- Action of the untruncated grid Hamiltonian on an electron-valued nuclear wavefunction. -/
def molecularGridAction (K : Matrix Grid Grid ℂ) (ε : ℝ)
    (H : Grid → Electronic →ₗ[ℂ] Electronic) (Ψ : Grid → Electronic) (x : Grid) : Electronic :=
  (ε : ℂ) • (∑ y, K x y • Ψ y) + H x (Ψ x)

/-- The single-surface nuclear Hamiltonian, with the clamped energy as the potential. -/
def bornOppenheimerGridAction (K : Matrix Grid Grid ℂ) (ε : ℝ) (surface : Grid → ℝ)
    (φ : Grid → ℂ) (x : Grid) : ℂ :=
  (ε : ℂ) * (K *ᵥ φ) x + (surface x : ℂ) * φ x

/-- On a product wavefunction in a clamped-electron eigenbranch, the full Hamiltonian gives the
lifted single-surface nuclear action plus the explicit variation term omitted in the approximation. -/
theorem bornOppenheimerGrid_split (K : Matrix Grid Grid ℂ) (ε : ℝ)
    (H : Grid → Electronic →ₗ[ℂ] Electronic) (χ : Grid → Electronic) (surface : Grid → ℝ)
    (hEigenbranch : ∀ x, H x (χ x) = (surface x : ℂ) • χ x) (φ : Grid → ℂ) (x : Grid) :
    molecularGridAction K ε H (fun y => φ y • χ y) x =
      bornOppenheimerGridAction K ε surface φ x • χ x +
        (ε : ℂ) • (∑ y, (K x y * φ y) • (χ y - χ x)) := by
  have kineticSplit : (∑ y, (K x y * φ y) • χ y) =
      (K *ᵥ φ) x • χ x + ∑ y, (K x y * φ y) • (χ y - χ x) := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  simp only [molecularGridAction, bornOppenheimerGridAction, map_smul, hEigenbranch, smul_smul]
  rw [kineticSplit, smul_add, ← mul_smul, add_smul, mul_comm (surface x : ℂ) (φ x)]
  abel

/-- A single-surface nuclear eigenstate lifted to a product wavefunction has a full molecular
eigenvalue residual bounded by the stencil-weighted electronic variation at each grid point. -/
theorem bornOppenheimerGrid_residual_bound (K : Matrix Grid Grid ℂ) (ε : ℝ)
    (H : Grid → Electronic →ₗ[ℂ] Electronic) (χ : Grid → Electronic) (surface : Grid → ℝ)
    (hEigenbranch : ∀ x, H x (χ x) = (surface x : ℂ) • χ x) (φ : Grid → ℂ) (energy : ℝ)
    (hNuclear : ∀ x, bornOppenheimerGridAction K ε surface φ x = (energy : ℂ) * φ x)
    (x : Grid) :
    ‖molecularGridAction K ε H (fun y => φ y • χ y) x - (energy : ℂ) • (φ x • χ x)‖ ≤
      |ε| * ∑ y, ‖K x y‖ * ‖φ y‖ * ‖χ y - χ x‖ := by
  rw [bornOppenheimerGrid_split K ε H χ surface hEigenbranch, hNuclear, mul_smul,
    add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
  simpa only [norm_smul, norm_mul] using
    (norm_sum_le Finset.univ (fun y => (K x y * φ y) • (χ y - χ x)))

end Coelestis.QuantumFoundations
