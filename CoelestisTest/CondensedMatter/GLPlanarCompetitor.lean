import Coelestis.CondensedMatter.GLPlanarCompetitor

open Coelestis.CondensedMatter Filter
open scoped Topology

-- The constant superconducting profile has zero limiting energy.
example : (0 : ℝ) ≤ 0 := by
  apply gl_planar_competitor_nonneg (1 / 2) 0 (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun x => hasDerivAt_const x 1)
    (fun x => hasDerivAt_const x 0) continuous_const continuous_const
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0)))
    (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)))
    ?_ (by norm_num)
  simpa [glPlanarDensity] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
