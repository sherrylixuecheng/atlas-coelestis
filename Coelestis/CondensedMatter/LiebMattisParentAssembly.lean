import Coelestis.CondensedMatter.LiebMattisDimer
import Coelestis.CondensedMatter.LiebMattisTrimer
import Coelestis.CondensedMatter.LiebMattisUnequalTrimer
import Coelestis.CondensedMatter.LiebMattisMarshallGroundSpin

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-!
  Human reference: E. Lieb and D. Mattis, "Ordering energy levels of
  interacting spin systems", J. Math. Phys. 3 (1962), 749--751,
  https://doi.org/10.1063/1.1703867.

  This parent assembly records the finite, explicitly formalized pieces of
  the Lieb--Mattis picture: the antiferromagnetic dimer and equal/unequal
  open trimers, together with the Marshall-ground-state implication for a
  finite connected bipartite graph.  It does not silently promote these
  finite cases to the full sector-ordering theorem.
-/
theorem lieb_mattis_parent_assembly {J a b : ℝ} (hJ : 0 < J) (ha : 0 < a) (hb : 0 < b) :
    (∀ v : Fin 4 → ℝ,
      -(3 * J / 4) * dimerNormSq v ≤ dimerExchangeEnergy J v ∧
        (dimerExchangeEnergy J v = -(3 * J / 4) * dimerNormSq v ↔
          dimerTotalSpinSq v = 0)) ∧
    ((∀ v : Fin 8 → ℝ, -J * trimerNormSq v ≤ trimerExchangeEnergy J v) ∧
      (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ trimerExchangeEnergy J v = -J * trimerNormSq v) ∧
      (∀ v : Fin 8 → ℝ, trimerExchangeEnergy J v = -J * trimerNormSq v →
        trimerTotalSpinSq v = fun i => 3 / 4 * v i)) ∧
    (let e := (a + b) / 4 - unequalTrimerLaplaceTop a b / 2
      (∀ v : Fin 8 → ℝ, e * trimerNormSq v ≤ unequalTrimerEnergy a b v) ∧
        (∃ v : Fin 8 → ℝ, v ≠ 0 ∧ unequalTrimerEnergy a b v = e * trimerNormSq v) ∧
        (∀ v : Fin 8 → ℝ, unequalTrimerEnergy a b v = e * trimerNormSq v →
          trimerTotalSpinSq v = fun i => 3 / 4 * v i)) := by
  refine ⟨?_, trimer_exchange_ground_spin_half hJ, unequal_trimer_ground_spin_half a b ha hb⟩
  intro v
  exact dimer_exchange_ground_singlet hJ v

end Coelestis.CondensedMatter
