import CoelestisStatements.SoftMatter.TubeTruncatedHorizon
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi

/-!
# PS-11 · First exit of a symmetric fixed-tube walk on fair coin paths

The sites run from 0 to m, with absorption at either endpoint. A coin
path selects one nearest-neighbor step per unit time. The finite capped
exit mean is obtained by separating the first toss from the remaining
tosses. Monotone convergence then gives the uncapped mean for independent
fair tosses. This fixed-tube result uses a prescribed discrete walk.
Microscopic Rouse dynamics and renewal after absorption are separate.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Coelestis.SoftMatter

/-- The number of tosses used before absorption or exhaustion of the finite path. -/
def tubeCoinCappedExit (m : ℕ) : {n : ℕ} → ℕ → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | n + 1, i, path =>
    if 0 < i ∧ i < m then
      1 + tubeCoinCappedExit m (n := n) (if path 0 then i + 1 else i - 1) (Fin.tail path)
    else 0

/-- Independent fair tosses indexed by the nonnegative integers. -/
noncomputable def tubeCoinPathMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ =>
    bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ)))

/-- The absorbing exit time, with infinite value when every horizon is exhausted. -/
noncomputable def tubeCoinExit (m i : ℕ) (path : ℕ → Bool) : ℝ≥0∞ :=
  ⨆ n : ℕ, (tubeCoinCappedExit m i (fun k : Fin n => path k.val) : ℝ≥0∞)

/-- The uniform mean over explicit finite coin paths agrees with the backward recursion. -/
theorem tube_coin_capped_exit_mean (m n i : ℕ) :
    (∑ path : Fin n → Bool, (tubeCoinCappedExit m i path : ℝ)) / 2 ^ n =
      tubeTruncatedMean m 1 n i := by
  sorry

/-- The expected exit time for the infinite fair-coin path is quadratic in the start site. -/
theorem tube_coin_exit_lintegral (m : ℕ) (hm : 0 < m) (i : ℕ) (hi : i ≤ m) :
    (∫⁻ path, tubeCoinExit m i path ∂tubeCoinPathMeasure) =
      ENNReal.ofReal ((i : ℝ) * ((m : ℝ) - i)) := by
  sorry

end Coelestis.SoftMatter
