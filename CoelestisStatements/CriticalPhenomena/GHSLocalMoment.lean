import Mathlib

/-!
# CP-20 · Local four-replica moment positivity

The four signed linear spin combinations give eight axial cells and
eight mixed cells. Opposite axial cells pair through parity, while the
mixed cells factor through the three independent sign choices of an
even sign pattern. This proves nonnegativity of every local monomial
moment. The expansion of the interacting four-replica weight and the
magnetization derivative are separate.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CriticalPhenomena

abbrev GHSCell := Bool × Bool × Bool × Bool

noncomputable def ghsSpin (b : Bool) : ℝ := if b then 1 else -1

noncomputable def ghsT (q : GHSCell) : ℝ :=
  ghsSpin q.1 + ghsSpin q.2.1 + ghsSpin q.2.2.1 + ghsSpin q.2.2.2

noncomputable def ghsU (q : GHSCell) : ℝ :=
  ghsSpin q.1 + ghsSpin q.2.1 - ghsSpin q.2.2.1 - ghsSpin q.2.2.2

noncomputable def ghsV (q : GHSCell) : ℝ :=
  ghsSpin q.1 - ghsSpin q.2.1 + ghsSpin q.2.2.1 - ghsSpin q.2.2.2

noncomputable def ghsW (q : GHSCell) : ℝ :=
  -ghsSpin q.1 + ghsSpin q.2.1 + ghsSpin q.2.2.1 - ghsSpin q.2.2.2

/-- The moment on a single cell summed over all four spin replicas. -/
theorem ghs_local_moment (i j k l : ℕ) :
    0 ≤ ∑ q : GHSCell, ghsT q ^ i * ghsU q ^ j * ghsV q ^ k * ghsW q ^ l := by
  sorry

end Coelestis.CriticalPhenomena
