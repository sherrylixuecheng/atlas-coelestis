import Coelestis.CondensedMatter.HaldaneValleyIndex

namespace Coelestis.CondensedMatter

example : haldaneNorthValleyIndex 0 1 = 1 := by
  rw [haldane_north_valley_index]
  all_goals norm_num

example : haldaneNorthValleyIndex 0 (-1) = -1 := by
  rw [haldane_north_valley_index]
  all_goals norm_num

example : haldaneNorthValleyIndex 6 1 = 0 := by
  rw [haldane_north_valley_index]
  all_goals norm_num

end Coelestis.CondensedMatter
