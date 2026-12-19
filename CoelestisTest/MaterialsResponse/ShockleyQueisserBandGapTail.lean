import Coelestis.MaterialsResponse.ShockleyQueisserBandGapTail

open Coelestis.MaterialsResponse Filter
open scoped Topology

example :
    Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0) := by
  simpa using radiative_band_gap_power_tail (fun _ => 0) 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simp [MeasureTheory.IntegrableOn])
    (by simp [MeasureTheory.IntegrableOn]) (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (by simp)
