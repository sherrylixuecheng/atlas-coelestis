import Mathlib
set_option autoImplicit false
open scoped BigOperators
open Matrix QM.Finite
namespace Coelestis.CondensedMatter
variable {K a n : Type*} [AddCommGroup K] [Fintype K] [Fintype a] [Fintype n] [DecidableEq n]
theorem tknn_parent_quantized_conductance
    (u : K → Matrix a n ℂ) (x y : K)
    (hLinkX : ∀ k, overlapLink u x k ≠ 0)
    (hLinkY : ∀ k, overlapLink u y k ≠ 0)
    (e h : ℝ) :
    gridHallConductance e h u x y = (e ^ 2 / h) * latticeChernNumber u x y := by sorry
end Coelestis.CondensedMatter
