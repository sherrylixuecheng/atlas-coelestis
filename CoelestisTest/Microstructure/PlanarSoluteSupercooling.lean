import Coelestis.Microstructure.PlanarSoluteSupercooling

namespace Coelestis.Microstructure.Test

example : planarLiquidusRise 1 1 1 1 (1/2) 0 = 0 := by
  simp [planarLiquidusRise]

example : 0 < deriv (fun x => planarLiquidusRise 1 1 1 1 (1/2) x - (1/2) * x) 0 :=
  (planar_supercooling_threshold 1 1 1 1 (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

end Coelestis.Microstructure.Test
