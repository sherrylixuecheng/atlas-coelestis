import Coelestis.SoftMatter.TubeTruncatedHorizon

/-! # Symmetric two-step tube: its middle site exits on the first jump. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open Filter
open scoped Topology

example : tubeTruncatedMean 2 3 1 1 = 3 := by
  norm_num [tubeTruncatedMean]

example : Tendsto (fun n => tubeTruncatedMean 2 3 n 1) atTop (𝓝 3) := by
  convert tube_truncatedMean_tendsto 2 (by decide) 3 (by norm_num) 1 (by decide) using 1 <;>
    norm_num

end Coelestis.SoftMatter
