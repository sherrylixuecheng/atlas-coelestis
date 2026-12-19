import Coelestis.ManyBody.EtaPairOptimalFilling

/-! # On three sites, two pairs give the largest exhibited occupation. -/
namespace CoelestisTest.ManyBody

open Coelestis.ManyBody QM.ManyBody

example : etaPairOccupation 3 1 ≤ etaPairOccupation 3 2 :=
  (eta_pair_optimal_filling 1 1).1

example : etaPairOccupation 3 2 = 4 / 3 := by norm_num [etaPairOccupation]

end CoelestisTest.ManyBody
