import Coelestis.Correlation.EpsteinNesbet

/-!
# CR-14 · Two coupled determinants

The determinant energies are 1 and 3, with conjugate couplings `-I` and `I`.
The reference determinant at energy 1 has a second-order shift of −1/2.
-/

set_option autoImplicit false

namespace Coelestis.Correlation.Test

open FQChem.StatePrep.PerturbationTheory

private def twoDeterminants : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -Complex.I], ![Complex.I, 3]]

private theorem twoDeterminants_hermitian : twoDeterminants.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twoDeterminants]

private theorem twoDeterminants_isolated (i : Fin 2) (hi : i ≠ 0) :
    (twoDeterminants i i).re ≠ (twoDeterminants 0 0).re := by
  fin_cases i
  · exact (hi rfl).elim
  · norm_num [twoDeterminants]

private theorem excitedLabel : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by
  decide

/-- The partition retains the excited determinant energy and the complex coupling. -/
example : enUnperturbed twoDeterminants 1 1 = 3 ∧
    enPerturbation twoDeterminants 1 0 = Complex.I := by
  constructor
  · norm_num [enUnperturbed, enDiagonalEnergy, twoDeterminants]
  · have hNe : (1 : Fin 2) ≠ 0 := by decide
    simp [enPerturbation, enUnperturbed, Matrix.diagonal_apply_ne _ hNe, twoDeterminants]

/-- The hypotheses can hold together with nonzero coupling and a nonzero EN2 coefficient. -/
example : ∃ a b, CoefficientEquations (enDiagonalEnergy twoDeterminants)
    (enPerturbation twoDeterminants) 0 a b 0 (-(1 / 2)) := by
  obtain ⟨⟨a, b, E₁, E₂, hCoeffs⟩, hAll⟩ :=
    epsteinNesbet_coefficients twoDeterminants 0 twoDeterminants_hermitian
      twoDeterminants_isolated
  obtain ⟨hLinear, hQuadratic⟩ := hAll a b E₁ E₂ hCoeffs
  have hKnown : (∑ i ∈ Finset.univ.erase (0 : Fin 2),
      Complex.normSq (twoDeterminants i 0) /
        ((twoDeterminants 0 0).re - (twoDeterminants i i).re)) = -(1 / 2) := by
    norm_num [excitedLabel, twoDeterminants]
  have hExact : E₂ = -(1 / 2) := by
    simpa only [hKnown, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using hQuadratic
  exact ⟨a, b, by simpa only [hLinear, hExact] using hCoeffs⟩

end Coelestis.Correlation.Test
