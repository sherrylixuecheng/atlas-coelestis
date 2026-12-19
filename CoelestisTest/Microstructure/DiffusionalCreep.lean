import Coelestis.Microstructure.DiffusionalCreep

namespace Coelestis.Microstructure.Test

-- Unit stress, atomic volume, diffusivity and thermal energy. A grain of size
-- two has lattice strain rate 1/4, or boundary strain rate 1/8 at unit width.
example : (1 / 4 : ℝ) = 1 * 1 * 1 / (1 * 2 ^ 2) :=
  nabarro_herring_creep 1 1 1 1 2 1 (1 / 2) (1 / 2) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (1 / 8 : ℝ) = 1 * 1 * 1 * 1 / (1 * 2 ^ 3) :=
  coble_creep 1 1 1 1 1 2 1 (1 / 2) (1 / 2) (1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Microstructure.Test
