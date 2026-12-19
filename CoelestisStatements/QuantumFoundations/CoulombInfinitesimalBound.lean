import QM.Schrodinger.Molecular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# QM-25 · Infinitesimal kinetic relative bound for Coulomb sums

The imported molecular Kato estimate fixes the relative-bound coefficient
at one half. The underlying Hardy estimate and a variable Young
inequality give every positive coefficient on the kinetic domain, with
explicit residual constant κ²/(4ε). This also supports transferring the
bound under graph-norm comparison, but no alternative kinetic closure is
constructed here.
-/
namespace Coelestis.QuantumFoundations

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap
open scoped SchwartzMap

/-- Every positive relative kinetic coefficient is admissible for the
same finite Coulomb potential sum. -/
theorem coulomb_infinitesimal_relative_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm d) (Q : SpaceDQuantumSystem d)
    (hQ : Q.potential = coulombSum T) {ε : ℝ} (hε : 0 < ε)
    (x : (kineticOperator (Q := Q)).domain) :
    ‖Q.potentialOperator ⟨x, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ x.2⟩‖ ≤
      ε * ‖kineticOperator (Q := Q) x‖ + Q.sumKappa T ^ 2 / (4 * ε) * ‖(x : Q.HS)‖ := by
  sorry

end Coelestis.QuantumFoundations
