import Coelestis.QuantumFoundations.CoulombInfinitesimalBound
import Mathlib.Tactic.NormNum

/-! # The empty molecular potential admits a concrete quantum-system witness. -/
namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger

private def freeParticle : SpaceDQuantumSystem 3 :=
  ⟨1, by norm_num, fun _ ↦ 0⟩

private def terms : Empty → CoulombTerm 3 := Empty.elim

private theorem emptyPotential : freeParticle.potential = coulombSum terms := by
  funext x
  simp [freeParticle, coulombSum]

example (x : (kineticOperator (Q := freeParticle)).domain) :
    ‖freeParticle.potentialOperator ⟨x, freeParticle.kineticOperator_domain_le_potentialOperator_domain_sum
      terms emptyPotential x.2⟩‖ ≤
      (1 / 3) * ‖kineticOperator (Q := freeParticle) x‖ +
        freeParticle.sumKappa terms ^ 2 / (4 * (1 / 3)) * ‖(x : freeParticle.HS)‖ :=
  coulomb_infinitesimal_relative_bound terms freeParticle emptyPotential (by norm_num) x

end CoelestisTest.QuantumFoundations
