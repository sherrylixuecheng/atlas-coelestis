import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import CoelestisStatements.Inorganic.BondValence

/-!
# IC-12 · Exact bond-valence sums without Pauling's second rule

**Theory.** Finite bond graph of `BondValence`. Pauling's rule asks that the strengths
`zC / (coordination number)` received by each anion add up to its charge.

**Results.** Equal bonds around each cation cannot be dropped in `bondValenceSums_pauling_iff`: a
trivalent cation with a double and a single bond and a monovalent cation, with two divalent
anions (the connectivity of O=M–O–H), has exact bond-valence sums with positive valences while
the Pauling sums are `3/2` and `5/2` (`pauling_rule_fails_unequal_bonds`). What survives is the
mean: if every cation has a bond, the deviations of the Pauling sums add up to the charge
imbalance, hence to zero for a neutral compound (`pauling_deviation_sum`).

**Proof sketch.** Finite sums; summation by cations of `zC/n` over `n` bonds.

**Not covered.** Existence of valences for a given graph (treated in the accompanying note),
empirical statistics.
Catalogue id: IC-12 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.Inorganic

/-- Exact positive bond valences and neutrality do not imply Pauling's second rule. -/
theorem pauling_rule_fails_unequal_bonds :
    ∃ (cation anion : Fin 3 → Fin 2) (weight : Fin 3 → ℝ) (zC zA : Fin 2 → ℝ),
      (∀ e, 0 < weight e) ∧ (∀ c, bondValenceSum cation weight c = zC c) ∧
      (∀ a, bondValenceSum anion weight a = zA a) ∧
      bondValenceSum anion (paulingBondStrength cation zC) 0 = 3 / 2 ∧
      bondValenceSum anion (paulingBondStrength cation zC) 1 = 5 / 2 ∧
      zA 0 = 2 ∧ zA 1 = 2 := by
  sorry

/-- The deviations of the Pauling sums from the anion charges add up to the total cation charge
minus the total anion charge, whenever every cation has at least one bond. -/
theorem pauling_deviation_sum {E C A : Type*} [Fintype E] [Fintype C] [Fintype A]
    [DecidableEq C] [DecidableEq A] (cation : E → C) (anion : E → A) (zC : C → ℝ) (zA : A → ℝ)
    (hBonded : ∀ c, ∃ e, cation e = c) :
    ∑ a, (bondValenceSum anion (paulingBondStrength cation zC) a - zA a) =
      ∑ c, zC c - ∑ a, zA a := by
  sorry

end Coelestis.Inorganic
