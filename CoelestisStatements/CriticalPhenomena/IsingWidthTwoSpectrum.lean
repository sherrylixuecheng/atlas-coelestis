import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
import CoelestisStatements.CriticalPhenomena.IsingStripPressure
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# CP-05 · Exact leading eigenvalue of the width-two periodic Ising strip

On vectors constant within the global spin-flip classes of aligned
and opposed rows, the symmetric transfer reduces to a two-by-two matrix. The positive root and its positive
eigenvector give the pressure at every real coupling, with the two
horizontal bonds counted as in the periodic torus convention. Larger
widths and the infinite-width limit require a separate spectral analysis.
-/

set_option autoImplicit false
open Filter Matrix
open scoped BigOperators Matrix Topology

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

noncomputable def isingWidthTwoRate (K : ℝ) : ℝ :=
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  (A + D + Real.sqrt ((A - D) ^ 2 + 16)) / 2

theorem ising_width_two_positive_rate (K : ℝ) :
    0 < isingWidthTwoRate K ∧
      ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
        isingTorusTransfer 1 K *ᵥ v = isingWidthTwoRate K • v := by
  sorry

theorem ising_width_two_pressure (K : ℝ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h K) / ((h : ℝ) + 1) / 2)
      atTop (𝓝 (Real.log (isingWidthTwoRate K) / 2)) := by
  sorry

end Coelestis.CriticalPhenomena
