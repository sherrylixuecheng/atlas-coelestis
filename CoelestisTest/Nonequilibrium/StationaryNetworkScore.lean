import Coelestis.Nonequilibrium.StationaryNetworkScore

open Coelestis.Nonequilibrium

example : networkScore 3 1 = 1/2 := by norm_num [networkScore]

example : 2 * (∑ _ : Unit, (networkScore 3 1)^2 * (3+1)) ≤
    ∑ _ : Unit, (3-1 : ℝ) * Real.log (3/1) :=
  network_score_information (fun _ : Unit => 3) (fun _ => 1)
    (by intros; norm_num) (by intros; norm_num)
