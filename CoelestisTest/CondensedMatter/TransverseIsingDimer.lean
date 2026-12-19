import Coelestis.CondensedMatter.TransverseIsingDimer

/-! # Transverse Ising dimer tests (CD-51, a finite subcase of CD-24) -/

namespace Coelestis.CondensedMatter

example : transverseIsingDimerBlock 2 3 false 0 0 = -6 := by
  norm_num [transverseIsingDimerBlock]

example : (transverseIsingDimer 1 0).charpoly.eval 1 = 0 := by
  norm_num [transverse_ising_dimer_charpoly]

end Coelestis.CondensedMatter
