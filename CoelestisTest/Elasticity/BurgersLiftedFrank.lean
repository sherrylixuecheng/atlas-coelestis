import Coelestis.Elasticity.BurgersLiftedFrank

open Set Filter Topology
namespace Coelestis.Elasticity

example : burgersTriangle (fun i j : ℤ => j - i) 0 1 4 = 0 := by
  norm_num [burgersTriangle]

example : burgersTriangle (fun i j : ℤ => if i = 2 ∧ j = 0 then 1 else j - i) 0 1 2 = 3 := by
  norm_num [burgersTriangle]

end Coelestis.Elasticity
