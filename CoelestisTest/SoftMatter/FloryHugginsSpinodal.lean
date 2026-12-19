import Coelestis.SoftMatter.FloryHugginsSpinodal

/-! The ideal equimolar binary mixture is a strictly stable interior composition. -/
namespace CoelestisTest.SoftMatter

open ComparatorChallenges.FloryHugginsSpinodal

example : LocallyStable 2 idealNcap idealChi equimolar :=
  Coelestis.SoftMatter.floryHugginsSpinodal 2 idealNcap idealChi equimolar
    spinodalCriterion_witness.1 spinodalCriterion_witness.2.1 spinodalCriterion_witness.2.2

example : hessian 2 idealNcap idealChi equimolar 0 0 = 2 := by
  norm_num [hessian, idealNcap, idealChi, equimolar]

end CoelestisTest.SoftMatter
