import Coelestis.SoftMatter.TubeCoinPathExit

/-! A fixed right-moving path reaches an endpoint, while a one-site interior exits after one toss. -/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.SoftMatter

example : tubeCoinCappedExit 3 1 (fun _ : Fin 4 => true) = 2 := by decide

example : tubeCoinCappedExit 3 1 (fun k : Fin 4 => k.val % 2 == 0) = 4 := by decide

example : (∫⁻ path, tubeCoinExit 2 1 path ∂tubeCoinPathMeasure) = 1 := by
  rw [tube_coin_exit_lintegral 2 (by decide) 1 (by decide)]
  norm_num

end Coelestis.SoftMatter
