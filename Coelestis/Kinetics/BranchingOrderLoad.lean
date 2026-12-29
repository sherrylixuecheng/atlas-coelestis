import CyclicDualPhos.Q5Physical
import Mathlib.Tactic

/-!
# KN-17 (extension draft) · The class-wide order condition is a special case of the load condition

**Theory and setting.** The upstream closed branching network under rapid binding equilibrium
(`CyclicDualPhos.Q5`), with catalytic constants `c₁, c₂ > 0`, second dissociation constant `J > 0`,
branching fraction `q > 0` and total substrate `S > 0`.

**Result.** `c₂ ≤ q c₁` implies `c₂ S < q c₁ (J + S)` for every `S > 0`. Hence the convergence
statement under the order condition (`physical_order` upstream) follows from the one under the
small-load condition (`physical_load`, KN-17.1), for every amount of substrate.

**Proof sketch.** `c₂ S ≤ q c₁ S < q c₁ (J + S)` because `q c₁ J > 0`.

Catalogue id: KN-17. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open CyclicDualPhos.Q5 CyclicDualPhos.Q5.Physical

open CyclicDualPhos.Q5.Fraction

/-- The order condition implies the strict small-load condition at every positive load. -/
theorem branching_load_of_order (c₁ c₂ q J S : ℝ) (hFirst : 0 < c₁) (hFraction : 0 < q)
    (hDissociation : 0 < J) (hLoad : 0 < S) (hOrder : c₂ ≤ q * c₁) :
    c₂ * S < q * c₁ * (J + S) := by
  calc
    c₂ * S ≤ q * c₁ * S := mul_le_mul_of_nonneg_right hOrder hLoad.le
    _ < q * c₁ * (J + S) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_left S hDissociation) (mul_pos hFraction hFirst)

/-- Convergence under the order condition, obtained from the small-load theorem. -/
theorem branching_limits_of_order {ι : Type} [Fintype ι] [Nonempty ι] (R : Routing ι)
    (C : ι → Chemistry) {S : ℝ} (hLoad : 0 < S)
    (hSingle : ∀ i, (C i).pair = false → R.q i = 1)
    (hOrder : ∀ i, (C i).pair = true → (C i).c₂ ≤ R.q i * (C i).c₁) :
    Limits R C S := by
  apply physical_load R C hLoad hSingle
  intro i hi
  exact branching_load_of_order (C i).c₁ (C i).c₂ (R.q i) (C i).J S
    (C i).first (R.hq i) (C i).hj hLoad (hOrder i hi)

end Coelestis.Kinetics
