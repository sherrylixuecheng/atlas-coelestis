import Coelestis.Nonequilibrium.PeriodicBirkhoff

namespace Coelestis.Nonequilibrium.Test

open Filter
open scoped Topology

/-- The two-cycle exchanging zero and one has orbit average one half. -/
example : Tendsto (fun n => birkhoffAverage ℝ Bool.not
    (fun x => if x then 1 else 0) n false) atTop (𝓝 ((1 : ℝ) / 2)) := by
  have h := periodic_birkhoff_average Bool.not (fun x => if x then 1 else 0)
    false 2 (by decide) (by decide)
  have hAvg : birkhoffAverage ℝ Bool.not (fun x => if x then 1 else 0) 2 false =
      (1 : ℝ) / 2 := by
    norm_num [birkhoffAverage, birkhoffSum_succ_apply, birkhoffSum_one_apply]
  rwa [hAvg] at h

end Coelestis.Nonequilibrium.Test
