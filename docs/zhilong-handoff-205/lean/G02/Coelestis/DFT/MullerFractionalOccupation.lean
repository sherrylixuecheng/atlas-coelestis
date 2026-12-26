import Coelestis.DFT.MullerFunctional

/-!
# DF-36 · Idempotency is needed for the Müller = Hartree–Fock identity

One spin orbital, no one-body term, unit repulsion and occupation `1/4`. The density matrix is
positive semidefinite and at most one, but not idempotent. Its Hartree–Fock energy is `0`
(direct and exchange cancel) and its Müller energy is `½(1/16 - 1/4) = -3/32`.
This refutes DF-36.1 with the hypothesis `γ * γ = γ` removed. It says nothing about the exact
energy or about the continuum statement of DF-13.
Catalogue id: DF-36. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Matrix
open scoped ComplexOrder MatrixOrder

/-- One orbital with occupation `1/4`. -/
noncomputable def quarterOccupation : Matrix (Fin 1) (Fin 1) ℂ :=
  diagonal fun _ => ((1 / 4 : ℝ) : ℂ)

/-- The occupation matrix is positive semidefinite. -/
theorem quarterOccupation_posSemidef : quarterOccupation.PosSemidef :=
  posSemidef_diagonal_iff.mpr fun _ => Complex.zero_le_real.mpr (by norm_num)

private theorem sqrt_quarterOccupation :
    CFC.sqrt quarterOccupation = diagonal fun _ => ((1 / 2 : ℝ) : ℂ) := by
  apply CFC.sqrt_unique
  · unfold quarterOccupation
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul]
    norm_num
  · exact Matrix.nonneg_iff_posSemidef.mpr
      (posSemidef_diagonal_iff.mpr fun _ => Complex.zero_le_real.mpr (by norm_num))

/-- The two functionals differ at fractional occupation. -/
theorem muller_ne_hartreeFock_quarter :
    mullerEnergy 0 1 quarterOccupation = -(3 / 32) ∧
      QM.ManyBody.hfEnergy 0 1 quarterOccupation = 0 := by
  constructor
  · unfold mullerEnergy
    rw [sqrt_quarterOccupation]
    simp [quarterOccupation, Fin.sum_univ_one, Matrix.one_apply] <;> norm_num
  · simp [QM.ManyBody.hfEnergy, QM.ManyBody.pairForm, Fin.sum_univ_one]

/-- The projection identity fails without idempotency. -/
theorem muller_projection_identity_needs_idempotency :
    ¬ ∀ (h : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      (γ : Matrix (Fin 1) (Fin 1) ℂ), γ.PosSemidef →
        mullerEnergy h V γ = QM.ManyBody.hfEnergy h V γ := by
  intro hAll
  have h := hAll 0 1 quarterOccupation quarterOccupation_posSemidef
  rw [muller_ne_hartreeFock_quarter.1, muller_ne_hartreeFock_quarter.2] at h
  norm_num at h

end Coelestis.DFT
