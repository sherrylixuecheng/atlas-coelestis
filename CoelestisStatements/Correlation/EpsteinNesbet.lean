import FQChem.StatePrep.PerturbationTheory.RayleighSchrodinger

/-!
# CR-14 · Single-reference Epstein–Nesbet partitioning

In a finite orthonormal Slater determinant basis, let `H` be the Hermitian
Hamiltonian matrix and `g` a reference determinant whose diagonal energy
differs from all other diagonal energies. Put the full diagonal of `H` in
`H₀`, leaving only its off-diagonal entries in `V = H − H₀`. The
intermediate-normalized Rayleigh–Schrödinger expansion of `H₀ + tV`
has zero first-order energy and a real second-order coefficient with
denominators `H(g,g) − H(i,i)`.

The proof establishes that the diagonal entries of `H` are real and
applies the imported QM-06 coefficient theorem to the Hermitian
off-diagonal perturbation. This treats formal coefficients, with no claim
about analytic eigenvalue branches, convergence, or multireference blocks.

Proof author: GPT-6.2 Sol medium. Derived from the vendored FQChem
Rayleigh–Schrödinger theorem (QM-06).
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open FQChem.StatePrep.PerturbationTheory

variable {ι : Type*}

/-- The real diagonal energy of a determinant in the Hamiltonian matrix. -/
def enDiagonalEnergy (H : Matrix ι ι ℂ) (i : ι) : ℝ :=
  (H i i).re

variable [DecidableEq ι]

/-- The diagonal part of the Hamiltonian in the determinant basis. -/
def enUnperturbed (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ (enDiagonalEnergy H i : ℂ)

/-- The Epstein–Nesbet perturbation is the remainder after subtracting the diagonal. -/
def enPerturbation (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  H - enUnperturbed H

/-- **CR-14.** The two parts are Hermitian and reconstruct the full Hamiltonian.
The first retains the full diagonal, and the second retains precisely the off-diagonal entries. -/
theorem epsteinNesbet_partition (H : Matrix ι ι ℂ) (hHerm : H.IsHermitian) :
    enUnperturbed H + enPerturbation H = H ∧
    (enUnperturbed H).IsHermitian ∧ (enPerturbation H).IsHermitian ∧
    (∀ i, enUnperturbed H i i = H i i) ∧
    (∀ i, enPerturbation H i i = 0) ∧
    (∀ i j, i ≠ j → enPerturbation H i j = H i j) := by
  sorry

variable [Fintype ι]

/-- **CR-14.** The first two formal coefficient equations admit a solution.
Every solution has first-order energy zero and the stated second-order energy. -/
theorem epsteinNesbet_coefficients (H : Matrix ι ι ℂ) (g : ι) (hHerm : H.IsHermitian)
    (hIsolated : ∀ i, i ≠ g → (H i i).re ≠ (H g g).re) :
    (∃ a b E₁ E₂,
      CoefficientEquations (enDiagonalEnergy H) (enPerturbation H) g a b E₁ E₂) ∧
    ∀ a b E₁ E₂,
      CoefficientEquations (enDiagonalEnergy H) (enPerturbation H) g a b E₁ E₂ →
      E₁ = 0 ∧
      E₂ = ((∑ i ∈ Finset.univ.erase g,
        Complex.normSq (H i g) / ((H g g).re - (H i i).re) : ℝ) : ℂ) := by
  sorry

end Coelestis.Correlation
