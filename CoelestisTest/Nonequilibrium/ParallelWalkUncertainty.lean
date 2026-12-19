import Coelestis.Nonequilibrium.ParallelWalkUncertainty

namespace Coelestis.Nonequilibrium.Test

/-- A channel of forward rate two, backward rate one and unit weight at unit duration. -/
example : (2 : ℝ) ≤ 3 * Real.log 2 := by
  have h := parallelWalkUncertainty (ι := Unit) (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (by intro i; norm_num) (by intro i; norm_num) (T := 1) (by norm_num)
  simp at h
  norm_num at h
  exact h

end Coelestis.Nonequilibrium.Test
