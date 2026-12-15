import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Zimm–Bragg chain (BC-11)

The state 0 is coil and 1 is helix. A coil has unit weight, the first helix state of a
run has weight `σ * s`, and subsequent helix states in the run have weight `s`.
An open chain starts after a virtual coil with no constraint on the last state.
Sum over all binary words, splitting at the first letter for the matrix identity.
The normalized partition sum has a positive limit for `s > 0` and `0 < σ ≤ 1`,
from the two roots of the transfer matrix characteristic polynomial. The result
concerns a homogeneous chain with fixed parameters.
-/

namespace Coelestis.Biochemistry

open scoped BigOperators Matrix
open Filter

set_option autoImplicit false

/-- Weight for appending state `j` after state `i`. -/
def zimmBraggStep (σ s : ℝ) (i j : Fin 2) : ℝ :=
  if j = 0 then 1 else if i = 0 then σ * s else s

/-- Weight of a word given the state immediately before it. -/
def zimmBraggWeight (σ s : ℝ) : (n : ℕ) → Fin 2 → (Fin n → Fin 2) → ℝ
  | 0, _, _ => 1
  | n + 1, i, word =>
      zimmBraggStep σ s i (word 0) * zimmBraggWeight σ s n (word 0) (Fin.tail word)

/-- Open-chain partition sum, with state `i` at the virtual left boundary. -/
noncomputable def zimmBraggPartition (σ s : ℝ) (n : ℕ) (i : Fin 2) : ℝ :=
  ∑ word : Fin n → Fin 2, zimmBraggWeight σ s n i word

/-- Rows index the previous state and columns index the appended state. -/
def zimmBraggTransfer (σ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  zimmBraggStep σ s

/-- Summing over both final states gives the partition sum with the given left boundary. -/
theorem zimmBragg_partition_eq_transfer (σ s : ℝ) (n : ℕ) (i : Fin 2) :
    zimmBraggPartition σ s n i = ∑ j, (zimmBraggTransfer σ s ^ n) i j := by
  sorry

/-- Square root of the discriminant of the two-state transfer matrix. -/
noncomputable def zimmBraggGap (σ s : ℝ) : ℝ :=
  Real.sqrt ((s - 1) ^ 2 + 4 * σ * s)

/-- The dominant root of the transfer matrix characteristic polynomial. -/
noncomputable def zimmBraggRoot (σ s : ℝ) : ℝ :=
  (1 + s + zimmBraggGap σ s) / 2

/-- The coil-start partition sum divided by the dominant root to the chain length
converges to the explicit positive coefficient of the dominant root. -/
theorem zimmBragg_partition_scaled_limit (σ s : ℝ)
    (hs : 0 < s) (hσ : 0 < σ) (hσle : σ ≤ 1) :
    let lower := (1 + s - zimmBraggGap σ s) / 2
    let coefficient := (1 + σ * s - lower) / zimmBraggGap σ s
    0 < coefficient ∧ Tendsto
      (fun n : ℕ => zimmBraggPartition σ s n 0 / zimmBraggRoot σ s ^ n)
      atTop (nhds coefficient) := by
  sorry

/-- The bulk spectral helix fraction, expressed in terms of the transfer discriminant. -/
noncomputable def zimmBraggBulkFraction (σ s : ℝ) : ℝ :=
  (1 + (s - 1) / zimmBraggGap σ s) / 2

/-- Logarithmic response of the dominant partition factor to the propagation weight. -/
theorem zimmBragg_bulk_fraction_eq_log_response (σ s : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    zimmBraggBulkFraction σ s = s * deriv (fun x => Real.log (zimmBraggRoot σ x)) s := by
  sorry

/-- Strict increase of the bulk spectral helix fraction with propagation weight. -/
theorem zimmBragg_bulk_fraction_strictMono (σ : ℝ) (hσ : 0 < σ) :
    StrictMonoOn (zimmBraggBulkFraction σ) (Set.Ioi 0) := by
  sorry

/-- At unit propagation weight the bulk fraction is one half, and its slope has exact
inverse-square-root dependence on the nucleation weight. -/
theorem zimmBragg_bulk_fraction_midpoint (σ : ℝ) (hσ : 0 < σ) :
    zimmBraggBulkFraction σ 1 = 1 / 2 ∧
      HasDerivAt (zimmBraggBulkFraction σ) (1 / (4 * Real.sqrt σ)) 1 := by
  sorry

end Coelestis.Biochemistry
