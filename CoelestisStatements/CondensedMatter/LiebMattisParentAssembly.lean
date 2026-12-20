import CoelestisStatements.CondensedMatter.LiebMattisDimer
import CoelestisStatements.CondensedMatter.LiebMattisTrimer
import CoelestisStatements.CondensedMatter.LiebMattisUnequalTrimer
import CoelestisStatements.CondensedMatter.LiebMattisMarshallGroundSpin
import Mathlib

set_option autoImplicit false

namespace Coelestis.CondensedMatter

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
