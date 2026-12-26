import CoelestisStatements.ChemicalGraph.HuckelHeteroRing
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# CG-18 (extension draft) · The band-edge level of the SSH ring needs an even number of cells

**Theory and setting.** The bond-alternating Hückel (SSH) ring of `2n` sites, `n ≥ 1` cells, real
hoppings `t1` (even bonds) and `t2` (odd bonds), as defined in `HuckelHeteroRing`
(`sshRing`, `sshBondHopping`). For `n = 1` the two bonds join the same pair and add.

**Result.** For `t1 t2 ≠ 0` the value `|t1 − t2|` is a level if and only if `n` is even. For `n` odd
no eigenvalue satisfies `E² = (t1 − t2)²`. The one-cell ring with `t1 = 2`, `t2 = 1` therefore
refutes `sshRing_gap_attained` with `hEven` deleted.

**Proof sketch.** Squaring `H` on one sublattice gives
`t1 t2 (ψ(x+4) + ψ(x)) + (t1² + t2²) ψ(x+2) = E² ψ(x+2)`. At `E² = (t1 − t2)²` this says that
`D(x) = ψ(x) + ψ(x+2)` changes sign under `x ↦ x + 2`. Going `n` steps around the ring gives
`D = (−1)ⁿ D = −D`, so `D = 0`. Then `ψ` changes sign under the same shift and vanishes too.
The converse is `sshRing_gap_attained`.

**Assumption used.** `t1 t2 ≠ 0`: if one hopping vanishes, `|t1 − t2|` is a level for every `n`.

Catalogue id: CG-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Matrix

/-- For an odd number of cells and `t1 t2 ≠ 0`, no eigenvector of the SSH ring has energy
`E` with `E² = (t1 − t2)²`. -/
theorem sshRing_no_band_edge_of_odd (n : ℕ) [NeZero n] (hOdd : Odd n) (t1 t2 E : ℝ)
    (hProd : t1 * t2 ≠ 0) (hLevel : E ^ 2 = (t1 - t2) ^ 2) (ψ : ZMod (2 * n) → ℂ)
    (hEigen : sshRing n t1 t2 *ᵥ ψ = (E : ℂ) • ψ) : ψ = 0 := by
  sorry

/-- For `t1 t2 ≠ 0` the band-edge value `|t1 − t2|` is a level of the SSH ring if and only if the
number of cells is even. -/
theorem sshRing_band_edge_iff (n : ℕ) [NeZero n] (t1 t2 : ℝ) (hProd : t1 * t2 ≠ 0) :
    (∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ) ↔
      Even n := by
  sorry

/-- `sshRing_gap_attained` is false without `hEven`: the one-cell ring with `t1 = 2`, `t2 = 1`
does not have the level `|2 − 1|`. -/
theorem sshRing_gap_attained_needs_even :
    ¬ ∀ (n : ℕ) [NeZero n] (t1 t2 : ℝ),
      ∃ ψ : ZMod (2 * n) → ℂ, ψ ≠ 0 ∧ sshRing n t1 t2 *ᵥ ψ = ((|t1 - t2| : ℝ) : ℂ) • ψ := by
  sorry

end Coelestis.ChemicalGraph
