import Coelestis.Microstructure.CurvatureCoarseningBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace Coelestis.Microstructure.Test

example : Real.sqrt (1 ^ 2 + 2 * 1 * 1) ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ Real.sqrt (1 ^ 2 + 2 * 1 * 1) := by
  have hGrowth (s : ℝ) (hs : s ∈ Set.Icc 0 1) :
      HasDerivAt (fun z : ℝ => Real.sqrt (1 + 2 * z)) (1 / Real.sqrt (1 + 2 * s)) s := by
    have hp : 0 < 1 + 2 * s := by linarith [hs.1]
    have h := (((hasDerivAt_id s).const_mul (2 : ℝ)).const_add 1).sqrt hp.ne'
    convert h using 1
    <;> simp [id_eq] <;> ring
  have h := curvature_coarsening_sqrt_bounds (fun s => Real.sqrt (1 + 2 * s)) (fun _ => 1)
    1 1 1 (by norm_num) (by norm_num)
    (fun s hs => Real.sqrt_pos.2 (by linarith [hs.1])) (by simp) hGrowth
  convert h using 1 <;> norm_num

open Filter Topology in
example (L : ℝ → ℝ) (h : ∀ t ≥ 0, 0 < L t)
    (hd : ∀ t ≥ 0, HasDerivAt L (1 / L t) t) :
    Tendsto (fun t => L t / Real.sqrt t) atTop (𝓝 (Real.sqrt 2)) := by
  simpa using curvature_coarsening_limit L (fun _ => 1) 1 h hd tendsto_const_nhds

end Coelestis.Microstructure.Test
