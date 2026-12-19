import Coelestis.CondensedMatter.AndersonForbiddenRegionDecay

set_option autoImplicit false
namespace Coelestis.CondensedMatter

open Filter
open scoped Topology

example (n : ℕ) : |(0 : ℝ)| ≤ |(0 : ℝ)| * (1 / 2) ^ n := by simp

example : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end Coelestis.CondensedMatter
