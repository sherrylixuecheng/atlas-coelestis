import Coelestis.QuantumFoundations.CoulombInfinitesimalBound
import Mathlib.Tactic.NormNum

/-! # QM-25 tests

A hydrogen-like system (one electron, unit attractive charge at the origin) discharges every
hypothesis of `coulomb_infinitesimal_relative_bound`; the potential and the Hardy constant of
its single Coulomb term are checked against their closed forms. The empty-potential instance
is kept as an edge case. -/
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

/-- One electron (`N = 1`) attracted by a unit charge at the origin. -/
private noncomputable def nucleus : Unit → CoulombTerm (1 * 3) :=
  fun _ ↦ nucleusTerm (0 : Fin 1) (0 : EuclideanSpace ℝ (Fin 3)) (-1)

/-- The hydrogen-like system: unit mass, potential the single Coulomb term. -/
private noncomputable def hydrogenLike : SpaceDQuantumSystem (1 * 3) :=
  ⟨1, one_pos, coulombSum nucleus⟩

/-- Headline theorem with a nonzero singular potential and coefficient `ε = 1/10`. -/
example (x : (kineticOperator (Q := hydrogenLike)).domain) :
    ‖hydrogenLike.potentialOperator ⟨x, hydrogenLike.kineticOperator_domain_le_potentialOperator_domain_sum
      nucleus rfl x.2⟩‖ ≤
      (1 / 10) * ‖kineticOperator (Q := hydrogenLike) x‖ +
        hydrogenLike.sumKappa nucleus ^ 2 / (4 * (1 / 10)) * ‖(x : hydrogenLike.HS)‖ :=
  coulomb_infinitesimal_relative_bound nucleus hydrogenLike rfl (by norm_num) x

/-- Known answer: the potential is `-1/|r|`. -/
example (x : Space (1 * 3)) :
    hydrogenLike.potential x = -1 / ‖pos (0 : Fin 1) x‖ := by
  simp [hydrogenLike, coulombSum, nucleus, nucleusTerm_toFun]

private theorem nucleus_dirs_card : (nucleus ()).dirs.card = 3 := by
  simp only [nucleus, nucleusTerm]
  rw [Finset.card_image_of_injective _ (idx_injective 0)]
  simp

/-- Known answer: `κ = c²/λ · (2/(3-2))² · 2m/ℏ² = 8/ℏ²` for `c = -1`, `λ = 1`, `m = 1`. -/
example : (nucleus ()).kappa hydrogenLike = 8 / ((Constants.ℏ : ℝ)) ^ 2 := by
  rw [CoulombTerm.kappa, nucleus_dirs_card]
  simp only [nucleus, nucleusTerm, hydrogenLike]
  push_cast
  ring

end CoelestisTest.QuantumFoundations
