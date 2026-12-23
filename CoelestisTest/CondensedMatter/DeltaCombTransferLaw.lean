import Coelestis.CondensedMatter.DeltaCombTransferLaw
open Coelestis.CondensedMatter
open Matrix
example : deltaPointTransfer 3 *ᵥ (![2, 5] : Fin 2 → ℝ) = (![2, 11] : Fin 2 → ℝ) := by
  convert deltaPointTransfer_mulVec 3 2 5 using 1 <;> norm_num
example (g : ℝ) : (deltaPointTransfer g).det = 1 := deltaPointTransfer_det g
