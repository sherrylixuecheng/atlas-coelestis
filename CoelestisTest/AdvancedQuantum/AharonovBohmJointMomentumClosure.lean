import CoelestisStatements.AdvancedQuantum.AharonovBohmJointMomentumClosure

/-! The chosen joint coordinates are the two real Cartesian unit directions. -/

open Complex

namespace Coelestis.AdvancedQuantum

example : abMomentumDirection 0 = 1 ∧ abMomentumDirection 1 = I := by
  norm_num [abMomentumDirection]

end Coelestis.AdvancedQuantum
