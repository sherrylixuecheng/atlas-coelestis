import Coelestis.CriticalPhenomena.SimonLiebArticulation

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example (x : Bool) : (if !x then (1 : ℝ) else -1) = -(if x then 1 else -1) := by
  cases x <;> norm_num

example : (∑ b : Bool, (1 : ℝ)) = 2 := by simp

end Coelestis.CriticalPhenomena
