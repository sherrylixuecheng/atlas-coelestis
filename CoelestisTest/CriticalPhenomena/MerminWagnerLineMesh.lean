import Coelestis.CriticalPhenomena.MerminWagnerLineMesh

open Coelestis.CriticalPhenomena

example : (1 / 2 : ℝ) ≤ (1 + 2 * (1 - Real.cos 1))⁻¹ := by
  have h := mermin_wagner_line_mesh_bound 1 (by decide) 1 1
    (by norm_num) (by norm_num) (by norm_num)
  simpa [Finset.Icc_self, one_div] using h
