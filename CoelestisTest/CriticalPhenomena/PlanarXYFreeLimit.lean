import Coelestis.CriticalPhenomena.PlanarXYFreeLimit

open Coelestis.CriticalPhenomena Coelestis.CriticalPhenomena.FreeXY Filter Topology

example : planarXYCorrelation 1 2 (0,0) (1,0) ≤ planarXYCorrelation 3 2 (0,0) (1,0) :=
  planarXY_box_mono (by decide) (by norm_num) (by decide) (by decide)

example : Tendsto (fun n => planarXYCorrelation n 2 (0,0) (0,0)) atTop (𝓝 1) := by
  simp only [planarXYCorrelation_self]
  exact tendsto_const_nhds

example : ∃ r : ℝ, Tendsto (fun n => planarXYCorrelation n 1 (-3,2) (5,4)) atTop (𝓝 r) :=
  planarXY_free_limit zero_le_one _ _
