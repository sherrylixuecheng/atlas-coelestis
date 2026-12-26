import CoelestisStatements.DFT.MullerFunctional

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
theorem quarterOccupation_posSemidef : quarterOccupation.PosSemidef := by
  sorry

/-- The two functionals differ at fractional occupation. -/
theorem muller_ne_hartreeFock_quarter :
    mullerEnergy 0 1 quarterOccupation = -(3 / 32) ∧
      QM.ManyBody.hfEnergy 0 1 quarterOccupation = 0 := by
  sorry

/-- The projection identity fails without idempotency. -/
theorem muller_projection_identity_needs_idempotency :
    ¬ ∀ (h : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
      (γ : Matrix (Fin 1) (Fin 1) ℂ), γ.PosSemidef →
        mullerEnergy h V γ = QM.ManyBody.hfEnergy h V γ := by
  sorry

end Coelestis.DFT
